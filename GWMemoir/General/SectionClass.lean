import GWMemoir.General.LocalClass
import GWMemoir.General.SectionReading

/-!
# The class of a map and of a section along it, without an atlas

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.1 and 1.4 and
§3.1: a map `u : S → Q` on a nodal surface is of class `(k, δ)` if it is of class `H^k_loc` off the
nodes and of class `(k, δ)` in holomorphic polar coordinates at the nodal points; the same for a
section `η` along `u`, read in charts of `Q`.  For `k ≥ 3` this does not depend on the charts.

* `PtClass k δ f y`: a function `f : S → F` is of class `H^k_loc` at `y`, `y` not nodal, and of
  class `(k, δ)` at a nodal point `y`; **`PtClass.node_read`**: in every holomorphic coordinate;
  **`PtClass.comp`**: preserved by smooth maps of the target; `PtClass.pair`, `PtClass.clm`,
  `PtClass.sum`, `PtClass.of_smooth`, `PtClass.congr`, `PtClass.continuousAt`.
* `MapClass k δ u`: the class of a map; **`MapClass.read`**: in every chart of `Q`;
  `MapClass.of_contMDiff`: smooth maps are of every class `(k, δ)`, `0 ≤ δ < 2π`.
* `SecClass k δ u η`: the class of a section; **`SecClass.read`**: in every chart of `Q`;
  `SecClass.isContSection`: these sections are continuous; `SecClass.add`, `SecClass.smul`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {F F₂ G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F₂]
  [NormedSpace ℝ F₂] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {m : ℕ} {X : NodalSurface m} {k : ℕ} {δ : ℝ} {y : X.S}

/-! ## 1. The class of a function at a point -/

/-- The class `(k, δ)` of `f` at the nodal point `x`, in some holomorphic polar coordinate. -/
def NodeClass (k : ℕ) (δ : ℝ) (f : X.S → F) (x : X.S) : Prop :=
  ∃ φ : OpenPartialHomeomorph X.S ℂ, P1soHolChart X φ ∧ x ∈ φ.source ∧ φ x = 0 ∧
    EndClass k δ (fun p => f (φ.symm (expPolar p))) (f x)

/-- For a neighbourhood `U` of `x` the points `σ(s, t)` lie in `U` for large `s`. -/
lemma exists_polar_mem {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hx : x ∈ φ.source)
    (h0 : φ x = 0) {U : Set X.S} (hU : U ∈ 𝓝 x) :
    ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → expPolar p ∈ φ.target ∧ φ.symm (expPolar p) ∈ U := by
  have ht : (0 : ℂ) ∈ φ.target := h0 ▸ φ.map_source hx
  have h1 : φ.symm 0 = x := by rw [← h0, φ.left_inv hx]
  obtain ⟨s, hs⟩ := AreaR.areaR_exists_s_mem (inter_mem (φ.open_target.mem_nhds ht)
    ((φ.continuousAt_symm ht).preimage_mem_nhds (by rw [h1]; exact hU)))
  exact ⟨s, hs⟩

/-- The change of two holomorphic coordinates at a point. -/
lemma analytic_change {φ φ' : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ)
    (hφ' : P1soHolChart X φ') {x : X.S} (hx : x ∈ φ.source) (h0 : φ x = 0) (hx' : x ∈ φ'.source)
    (h0' : φ' x = 0) : AnalyticAt ℂ (fun w => φ (φ'.symm w)) 0 ∧ φ (φ'.symm 0) = 0 ∧
      deriv (fun w => φ (φ'.symm w)) 0 ≠ 0 := by
  have ht : (0 : ℂ) ∈ φ.target := h0 ▸ φ.map_source hx
  have ht' : (0 : ℂ) ∈ φ'.target := h0' ▸ φ'.map_source hx'
  have h1 : φ.symm 0 = x := by rw [← h0, φ.left_inv hx]
  have h1' : φ'.symm 0 = x := by rw [← h0', φ'.left_inv hx']
  have ha := p1ua_trans_analyticAt hφ' hφ ht' (by rw [h1']; exact hx)
  have ha' := p1ua_trans_analyticAt hφ hφ' ht (by rw [h1]; exact hx')
  have h2 : φ (φ'.symm 0) = 0 := by rw [h1', h0]
  refine ⟨ha, h2, fun hd => ?_⟩
  have h3 := HasDerivAt.comp (0 : ℂ) (h₂ := fun w => φ' (φ.symm w)) (h := fun w => φ (φ'.symm w))
    (by rw [h2]; exact ha'.differentiableAt.hasDerivAt) ha.differentiableAt.hasDerivAt
  have h4 : (fun w => φ' (φ.symm w)) ∘ (fun w => φ (φ'.symm w)) =ᶠ[𝓝 0] id := by
    filter_upwards [φ'.open_target.mem_nhds ht', (φ'.continuousAt_symm ht').preimage_mem_nhds
      (by rw [h1']; exact φ.open_source.mem_nhds hx)] with w hw hw'
    simp only [comp_apply, id_eq]
    rw [φ.left_inv hw', φ'.right_inv hw]
  have h5 := (h3.congr_of_eventuallyEq h4.symm).unique (hasDerivAt_id (0 : ℂ))
  rw [hd, mul_zero] at h5
  exact zero_ne_one h5

namespace NodeClass

variable {f g : X.S → F}

/-- **The class at a nodal point in every holomorphic coordinate.** -/
theorem read (h : NodeClass k δ f y) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : P1soHolChart X φ)
    (hy : y ∈ φ.source) (h0 : φ y = 0) :
    EndClass k δ (fun p => f (φ.symm (expPolar p))) (f y) := by
  obtain ⟨φ', hφ', hy', h0', h1⟩ := h
  obtain ⟨ha, h2, h3⟩ := analytic_change hφ' hφ hy' h0' hy h0
  obtain ⟨s, hs⟩ := exists_polar_mem hy h0 (φ'.open_source.mem_nhds hy')
  refine h1.change ha h2 h3 (s₂ := s) fun p q hp hq => ?_
  rw [hq, φ'.left_inv (hs p hp).2]

lemma congr (h : NodeClass k δ f y) (hg : f =ᶠ[𝓝 y] g) : NodeClass k δ g y := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h
  obtain ⟨s, hs⟩ := exists_polar_mem h2 h3 hg
  refine ⟨φ, h1, h2, h3, ?_⟩
  rw [← hg.self_of_nhds]
  exact h4.congr (s₁ := s) fun p hp => (hs p hp).2

lemma continuousAt [FiniteDimensional ℝ F] (hk : 3 ≤ k) (h : NodeClass k δ f y) :
    ContinuousAt f y := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h
  intro U hU
  obtain ⟨s, hs⟩ := h4.eventually hk hU
  have hball : φ ⁻¹' Metric.ball 0 (Real.exp (-2 * Real.pi * s)) ∈ 𝓝 y :=
    (φ.continuousAt h2).preimage_mem_nhds (by
      rw [h3]; exact Metric.ball_mem_nhds _ (Real.exp_pos _))
  change f ⁻¹' U ∈ 𝓝 y
  filter_upwards [hball, φ.open_source.mem_nhds h2] with z hz hzs
  change f z ∈ U
  by_cases hzy : z = y
  · rw [hzy]; exact mem_of_mem_nhds hU
  have hz0 : φ z ≠ 0 := fun h => hzy (φ.injOn hzs h2 (h.trans h3.symm))
  obtain ⟨p, hp, -⟩ := exists_expPolar_eq hz0
  have := hs p (HolAtlas.lt_of_norm_expPolar_lt (by rw [hp]; exact mem_ball_zero_iff.1 hz)).le
  rwa [hp, φ.left_inv hzs] at this

end NodeClass

/-- **The class `(k, δ)` of a function at a point**: `H^k_loc` off the nodes, and the class `(k, δ)`
in holomorphic polar coordinates at a nodal point. -/
def PtClass (k : ℕ) (δ : ℝ) (f : X.S → F) (y : X.S) : Prop :=
  (y ∉ nodalPts X → SobInvHloc k f y) ∧ (y ∈ nodalPts X → NodeClass k δ f y)

namespace PtClass

variable {f g : X.S → F}

lemma off (h : PtClass k δ f y) (hy : y ∉ nodalPts X) : SobInvHloc k f y := h.1 hy

/-- At a nodal point the class can be read in every holomorphic coordinate. -/
theorem node_read (h : PtClass k δ f y) (hy : y ∈ nodalPts X) {φ : OpenPartialHomeomorph X.S ℂ}
    (hφ : P1soHolChart X φ) (hys : y ∈ φ.source) (h0 : φ y = 0) :
    EndClass k δ (fun p => f (φ.symm (expPolar p))) (f y) := (h.2 hy).read hφ hys h0

lemma congr (h : PtClass k δ f y) (hg : f =ᶠ[𝓝 y] g) : PtClass k δ g y :=
  ⟨fun hy => LocClass.congr (h.1 hy) hg, fun hy => (h.2 hy).congr hg⟩

lemma continuousAt [FiniteDimensional ℝ F] (hk : 3 ≤ k) (h : PtClass k δ f y) :
    ContinuousAt f y := by
  by_cases hy : y ∈ nodalPts X
  · exact (h.2 hy).continuousAt hk
  · exact (h.1 hy).continuousAt

/-- **Smooth maps of the target preserve the class.** -/
theorem comp [FiniteDimensional ℝ F] (hk : 3 ≤ k) (h : PtClass k δ f y) {T : F → G}
    (hT : ∀ᶠ w in 𝓝 (f y), ContDiffAt ℝ ∞ T w) : PtClass k δ (fun z => T (f z)) y := by
  refine ⟨fun hy => LocClass.comp hk (h.1 hy) hT, fun hy => ?_⟩
  obtain ⟨φ, h1, h2, h3, h4⟩ := h.2 hy
  exact ⟨φ, h1, h2, h3, h4.comp hk hT⟩

lemma pair {g : X.S → F₂} (hf : PtClass k δ f y) (hg : PtClass k δ g y) :
    PtClass k δ (fun z => (f z, g z)) y := by
  refine ⟨fun hy => LocClass.pair (hf.1 hy) (hg.1 hy), fun hy => ?_⟩
  obtain ⟨φ, h1, h2, h3, h4⟩ := hf.2 hy
  exact ⟨φ, h1, h2, h3, h4.pair ((hg.2 hy).read h1 h2 h3)⟩

lemma clm (h : PtClass k δ f y) (L : F →L[ℝ] G) : PtClass k δ (fun z => L (f z)) y := by
  refine ⟨fun hy => LocClass.clm (h.1 hy) L, fun hy => ?_⟩
  obtain ⟨φ, h1, h2, h3, h4⟩ := h.2 hy
  exact ⟨φ, h1, h2, h3, h4.clm L⟩

lemma add (hf : PtClass k δ f y) (hg : PtClass k δ g y) : PtClass k δ (fun z => f z + g z) y := by
  refine ⟨fun hy => LocClass.add (hf.1 hy) (hg.1 hy), fun hy => ?_⟩
  obtain ⟨φ, h1, h2, h3, h4⟩ := hf.2 hy
  exact ⟨φ, h1, h2, h3, h4.add ((hg.2 hy).read h1 h2 h3)⟩

lemma const (hδ : 0 ≤ δ) (c : F) : PtClass k δ (fun _ : X.S => c) y := by
  refine ⟨fun _ => LocClass.const c, fun _ => ?_⟩
  obtain ⟨φ, h1, h2, h3⟩ := p1so_exists_holChart X y
  exact ⟨φ, h1, h2, h3, EndClass.const hδ c⟩

lemma sum {ι : Type*} (s : Finset ι) (hδ : 0 ≤ δ) {f : ι → X.S → F}
    (hf : ∀ i ∈ s, PtClass k δ (f i) y) : PtClass k δ (fun z => ∑ i ∈ s, f i z) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (k := k) (y := y) hδ (0 : F)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (hf i (Finset.mem_insert_self i s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

lemma mono {k' : ℕ} {δ' : ℝ} (hk : k' ≤ k) (h0 : 0 ≤ δ') (hδ : δ' ≤ δ) (h : PtClass k δ f y) :
    PtClass k' δ' f y := by
  refine ⟨fun hy => LocClass.mono hk (h.1 hy), fun hy => ?_⟩
  obtain ⟨φ, h1, h2, h3, h4⟩ := h.2 hy
  exact ⟨φ, h1, h2, h3, (h4.mono hk).mono_weight h0 hδ⟩

/-- **Smooth functions are of every class** `(k, δ)`, `0 ≤ δ < 2π`. -/
theorem of_smooth (hk : 3 ≤ k) (hδ : 0 ≤ δ) (hδ' : δ < 2 * Real.pi)
    (hf : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ f z) : PtClass k δ f y := by
  refine ⟨fun _ => LocClass.of_smooth hk hf, fun _ => ?_⟩
  obtain ⟨φ, h1, h2, h3⟩ := p1so_exists_holChart X y
  have ht : (0 : ℂ) ∈ φ.target := h3 ▸ φ.map_source h2
  have h4 : φ.symm 0 = y := by rw [← h3, φ.left_inv h2]
  have h5 := EndClass.of_smooth (k := k) hδ hδ' (g := fun w => f (φ.symm w)) (by
    filter_upwards [φ.open_target.mem_nhds ht, (φ.continuousAt_symm ht).eventually
      (by rw [h4]; exact hf)] with w hw hw'
    rw [← contMDiffAt_iff_contDiffAt]
    exact hw'.comp w (h1.smooth_symm w hw))
  rw [h4] at h5
  exact ⟨φ, h1, h2, h3, h5⟩

/-- Smooth multiples. -/
theorem smul [FiniteDimensional ℝ F] (hk : 3 ≤ k) {ρ : X.S → ℝ} (hρ : PtClass k δ ρ y)
    (h : PtClass k δ f y) : PtClass k δ (fun z => ρ z • f z) y :=
  (hρ.pair h).comp hk (T := fun q : ℝ × F => q.1 • q.2)
    (Eventually.of_forall fun _ => (contDiff_fst.smul contDiff_snd).contDiffAt)

/-- `A(z) v(z)` for a family of linear maps. -/
theorem clm_apply [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] (hk : 3 ≤ k)
    {A : X.S → F →L[ℝ] G} (hA : PtClass k δ A y) (h : PtClass k δ f y) :
    PtClass k δ (fun z => A z (f z)) y :=
  (hA.pair h).comp hk (T := fun q : (F →L[ℝ] G) × F => q.1 q.2)
    (Eventually.of_forall fun _ => (contDiff_fst.clm_apply contDiff_snd).contDiffAt)

end PtClass

/-! ## 2. The class of a map -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {u : X.S → Q}

/-- **A map `u : S → Q` of class `(k, δ)`** (Definition 1.4): continuous, and of class `(k, δ)` at
every point, in some chart of `Q`. -/
structure MapClass (k : ℕ) (δ : ℝ) (u : X.S → Q) : Prop where
  continuous : Continuous u
  cls : ∀ y, ∃ ψ : OpenPartialHomeomorph Q E, ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q ∧
    u y ∈ ψ.source ∧ PtClass k δ (fun z => ψ (u z)) y

/-- **The class of a map in every chart of `Q`.** -/
theorem MapClass.read (hk : 3 ≤ k) (hu : MapClass (E := E) k δ u) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hy : u y ∈ ψ.source) :
    PtClass k δ (fun z => ψ (u z)) y := by
  obtain ⟨ψ₀, h1, h2, h3⟩ := hu.cls y
  have h4 : ∀ᶠ w in 𝓝 (ψ₀ (u y)), ContDiffAt ℝ ∞ (fun w => ψ (ψ₀.symm w)) w := by
    have ht := ψ₀.map_source h2
    filter_upwards [ψ₀.open_target.mem_nhds ht, (ψ₀.continuousAt_symm ht).preimage_mem_nhds
      (by rw [ψ₀.left_inv h2]; exact ψ.open_source.mem_nhds hy)] with w hw hw'
    exact HolAtlas.contDiffAt_trans h1 hψ hw hw'
  refine (h3.comp hk h4).congr ?_
  filter_upwards [hu.continuous.continuousAt.preimage_mem_nhds (ψ₀.open_source.mem_nhds h2)]
    with z hz
  rw [ψ₀.left_inv hz]

lemma MapClass.mono {k' : ℕ} {δ' : ℝ} (hk : k' ≤ k) (h0 : 0 ≤ δ') (hδ : δ' ≤ δ)
    (hu : MapClass (E := E) k δ u) : MapClass (E := E) k' δ' u :=
  ⟨hu.continuous, fun y => let ⟨ψ, h1, h2, h3⟩ := hu.cls y; ⟨ψ, h1, h2, h3.mono hk h0 hδ⟩⟩

/-- **Smooth maps are of every class** `(k, δ)`, `0 ≤ δ < 2π`. -/
theorem MapClass.of_contMDiff (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) (hk : 3 ≤ k) (hδ : 0 ≤ δ)
    (hδ' : δ < 2 * Real.pi) : MapClass (E := E) k δ u := by
  refine ⟨hu.continuous, fun y => ⟨chartAt E (u y), HolAtlas.chartAt_mem _, mem_chart_source E _,
    PtClass.of_smooth hk hδ hδ' ?_⟩⟩
  filter_upwards [hu.continuous.continuousAt.preimage_mem_nhds
    ((chartAt E (u y)).open_source.mem_nhds (mem_chart_source E (u y)))] with z hz
  exact ((isSmoothChart_of_mem_maximalAtlas (HolAtlas.chartAt_mem (u y))).contMDiffAt hz).comp z
    hu.contMDiffAt

/-! ## 3. The class of a section -/

open HolAtlas

variable {ψ ψ' : OpenPartialHomeomorph Q E}

/-- **A section `η` of class `(k, δ)` along `u`**: of class `(k, δ)` at every point, in some chart
of `Q`. -/
def SecClass (k : ℕ) (δ : ℝ) (u : X.S → Q) (η : Section E X) : Prop :=
  ∀ y, ∃ ψ : OpenPartialHomeomorph Q E, ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q ∧
    u y ∈ ψ.source ∧ PtClass k δ (fun z => rd ψ (u z) (η z)) y

/-- The change of the chart of `Q` in the reading of a section. -/
theorem ptClass_rd_change (hk : 3 ≤ k) (hu : MapClass (E := E) k δ u)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    {η : Section E X} (hy : u y ∈ ψ.source) (hy' : u y ∈ ψ'.source)
    (h : PtClass k δ (fun z => rd ψ (u z) (η z)) y) :
    PtClass k δ (fun z => rd ψ' (u z) (η z)) y := by
  have h4 : ∀ᶠ w in 𝓝 (ψ (u y)), ContDiffAt ℝ ∞ (chg ψ ψ') w := by
    have ht := ψ.map_source hy
    filter_upwards [ψ.open_target.mem_nhds ht, (ψ.continuousAt_symm ht).preimage_mem_nhds
      (by rw [ψ.left_inv hy]; exact ψ'.open_source.mem_nhds hy')] with w hw hw'
    exact contDiffAt_chg hψ hψ' hw hw'
  refine (((hu.read hk hψ hy).comp hk h4).clm_apply hk h).congr ?_
  filter_upwards [hu.continuous.continuousAt.preimage_mem_nhds
    ((ψ.open_source.inter ψ'.open_source).mem_nhds ⟨hy, hy'⟩)] with z hz
  exact (rd_trans hψ hψ' hz.1 hz.2 _).symm

/-- **The class of a section in every chart of `Q`.** -/
theorem SecClass.read (hk : 3 ≤ k) (hu : MapClass (E := E) k δ u) {η : Section E X}
    (h : SecClass k δ u η) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hy : u y ∈ ψ.source) :
    PtClass k δ (fun z => rd ψ (u z) (η z)) y := by
  obtain ⟨ψ₀, h1, h2, h3⟩ := h y
  exact ptClass_rd_change hk hu h1 hψ h2 hy h3

/-- A section of class `(k, δ)`, `k ≥ 3`, is continuous. -/
theorem SecClass.isContSection (hk : 3 ≤ k) (hu : Continuous u) {η : Section E X}
    (h : SecClass k δ u η) : IsContSection u η :=
  isContSection_of_rd hu fun y => let ⟨ψ, h1, h2, h3⟩ := h y; ⟨ψ, h1, h2, h3.continuousAt hk⟩

lemma SecClass.zero (hδ : 0 ≤ δ) : SecClass k δ u (0 : Section E X) := fun y =>
  ⟨chartAt E (u y), chartAt_mem _, mem_chart_source E _, by
    simpa only [Pi.zero_apply, map_zero] using PtClass.const hδ (0 : E)⟩

lemma SecClass.add (hk : 3 ≤ k) (hu : MapClass (E := E) k δ u) {η η' : Section E X}
    (h : SecClass k δ u η) (h' : SecClass k δ u η') : SecClass k δ u (η + η') := fun y => by
  obtain ⟨ψ, h1, h2, h3⟩ := h y
  refine ⟨ψ, h1, h2, (h3.add (h'.read hk hu h1 h2)).congr (Eventually.of_forall fun z => ?_)⟩
  simp only [Pi.add_apply, map_add]

lemma SecClass.smul {η : Section E X} (h : SecClass k δ u η) (c : ℝ) :
    SecClass k δ u (c • η) := fun y => by
  obtain ⟨ψ, h1, h2, h3⟩ := h y
  refine ⟨ψ, h1, h2, (h3.clm (c • ContinuousLinearMap.id ℝ E)).congr
    (Eventually.of_forall fun z => ?_)⟩
  simp only [Pi.smul_apply, map_smul]; rfl

lemma SecClass.sum (hk : 3 ≤ k) (hu : MapClass (E := E) k δ u) (hδ : 0 ≤ δ) {ι : Type*}
    (s : Finset ι) {η : ι → Section E X} (h : ∀ i ∈ s, SecClass k δ u (η i)) :
    SecClass k δ u (∑ i ∈ s, η i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SecClass.zero hδ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact SecClass.add hk hu (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma SecClass.mono {k' : ℕ} {δ' : ℝ} (hk : k' ≤ k) (h0 : 0 ≤ δ') (hδ : δ' ≤ δ) {η : Section E X}
    (h : SecClass k δ u η) : SecClass k' δ' u η := fun y =>
  let ⟨ψ, h1, h2, h3⟩ := h y; ⟨ψ, h1, h2, h3.mono hk h0 hδ⟩

/-- Multiplication by a function of the class. -/
lemma SecClass.fun_smul (hk : 3 ≤ k) {ρ : X.S → ℝ} (hρ : ∀ y, PtClass k δ ρ y) {η : Section E X}
    (h : SecClass k δ u η) : SecClass k δ u (fun z => ρ z • η z) := fun y => by
  obtain ⟨ψ, h1, h2, h3⟩ := h y
  refine ⟨ψ, h1, h2, ((hρ y).smul hk h3).congr (Eventually.of_forall fun z => ?_)⟩
  exact (map_smul (rd ψ (u z)) (ρ z) (η z)).symm

end GWMemoir.General
