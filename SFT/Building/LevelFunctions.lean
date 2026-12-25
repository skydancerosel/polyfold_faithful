import SFT.Building.GluedStability
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Functions of the levels and of the orbits of a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3 (Definitions 3.1, 3.2) and Lecture 10.1; the
stability by components is that of HWZ, *Applications of Polyfold Theory I*, Definition 1.4 (iii) and Appendix 5.2.

The map `(a, u)` of a building has no limit at the punctures. The functions defined here are continuous on the whole surface, also at the
interface pairs, where their values at the two points agree, and they distinguish the components which are not stable:

* `BuildingData.lev B i l`: the function `σ(a - l)` on the floor `i`, `σ : ℝ → (0, 1)` increasing, `0` on the floors below and `1` on the floors above,
  `1` at the positive and `0` at the negative punctures of the floor `i`;
* `LoopFun Γ`: the continuous functions on `Q` which are constant on the loops of `Γ`; `BuildingData.rd B f`: the function `f ∘ u`, with the value
  of `f` on the periodic orbit at a puncture.

## Main results

* **`IsBuilding.continuous_lev`**, **`IsBuilding.continuous_rd`**.
* `exists_loopFun`: the functions `LoopFun Γ` separate the points of `Q` which do not lie on one loop.
* **`IsBuilding.area_eq_zero_of_rd`**: if all `f ∘ u` are constant on a component `C`, then `A(C) = 0`.
* **`IsBuilding.isTrivialCyl_of_rd`**: such a component is stable or a trivial cylinder; `IsBuilding.exists_lev_ne`: on a trivial cylinder of the floor
  `i` the function `lev B i l` is not constant.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-! ## 1. Functions which are constant on the orbits -/

/-- The continuous functions on `Q` which are constant on the loops of `Γ`. -/
abbrev LoopFun (Γ : Set (EmbeddedLoop E Q)) : Type := {f : Q → ℝ // Continuous f ∧ ∀ γ ∈ Γ, ∀ s s', f (γ.1 s) = f (γ.1 s')}

/-- **The functions `LoopFun Γ` separate the points which do not lie on one loop.** -/
theorem exists_loopFun [T2Space Q] [CompactSpace Q] {Γ : Set (EmbeddedLoop E Q)} (hΓ : Γ.Finite) (hd : LoopsApart E Γ) {q q' : Q} (hq : q ≠ q')
    (h : ∀ γ ∈ Γ, q ∈ range γ.1 → q' ∉ range γ.1) : ∃ f : LoopFun Γ, f.1 q ≠ f.1 q' := by
  have hcl : ∀ γ : EmbeddedLoop E Q, IsClosed (range γ.1) := fun γ => (isCompact_range γ.2.continuous).isClosed
  -- the loops through `q`, and the other ones
  set A : Set Q := {q} ∪ ⋃ γ ∈ {γ ∈ Γ | q ∈ range γ.1}, range γ.1 with hA
  set C : Set Q := {q'} ∪ ⋃ γ ∈ {γ ∈ Γ | q ∉ range γ.1}, range γ.1 with hC
  have h1 : IsClosed A := isClosed_singleton.union ((hΓ.subset fun _ h => h.1).isClosed_biUnion fun γ _ => hcl γ)
  have h2 : IsClosed C := isClosed_singleton.union ((hΓ.subset fun _ h => h.1).isClosed_biUnion fun γ _ => hcl γ)
  have h3 : Disjoint A C := by
    refine Set.disjoint_left.2 ?_
    rintro p (hp | hp) (hp' | hp')
    · exact hq (hp.symm.trans hp')
    · obtain ⟨γ, hγ, h4⟩ := mem_iUnion₂.1 hp'
      exact hγ.2 (mem_singleton_iff.1 hp ▸ h4)
    · obtain ⟨γ, hγ, h4⟩ := mem_iUnion₂.1 hp
      exact h γ hγ.1 hγ.2 (mem_singleton_iff.1 hp' ▸ h4)
    · obtain ⟨γ, hγ, h4⟩ := mem_iUnion₂.1 hp
      obtain ⟨γ', hγ', h5⟩ := mem_iUnion₂.1 hp'
      rcases hd γ hγ.1 γ' hγ'.1 with h6 | h6
      · exact hγ'.2 (h6 ▸ hγ.2)
      · exact Set.disjoint_left.1 h6 h4 h5
  obtain ⟨f, f0, f1, -⟩ := exists_continuous_zero_one_of_isClosed h1 h2 h3
  refine ⟨⟨f, f.continuous, fun γ hγ s s' => ?_⟩, ?_⟩
  · by_cases h4 : q ∈ range γ.1
    · have h5 : ∀ t, f (γ.1 t) = 0 := fun t => f0 (Or.inr (mem_iUnion₂.2 ⟨γ, ⟨hγ, h4⟩, t, rfl⟩))
      rw [h5, h5]
    · have h5 : ∀ t, f (γ.1 t) = 1 := fun t => f1 (Or.inr (mem_iUnion₂.2 ⟨γ, ⟨hγ, h4⟩, t, rfl⟩))
      rw [h5, h5]
  · change f q ≠ f q'
    rw [f0 (Or.inl rfl), f1 (Or.inl rfl)]
    exact zero_ne_one

namespace BuildingData

variable {X : NodedSurface} (B : BuildingData H X)

/-- The free special points: the free punctures and the marked points. -/
def free : Set X.S := B.neg ∪ B.mark ∪ B.pos

/-- `ε = 1` at a positive, `ε = -1` at a negative puncture. -/
def IsSign (z : X.S) (ε : ℝ) : Prop := (z ∈ B.posAll ∧ ε = 1) ∨ (z ∈ B.negAll ∧ ε = -1)

open Classical in
/-- **The level function** of the floor `i`. -/
def lev (i : ℕ) (l : ℝ) (x : X.S) : ℝ :=
  if B.floor x < i then 0 else if i < B.floor x then 1 else if x ∈ B.posAll then 1 else if x ∈ B.negAll then 0 else Real.sigmoid (B.a x - l)

/-- **The function `f ∘ u`**, with the value on the periodic orbit at a puncture. -/
def rd (f : Q → ℝ) (x : X.S) : ℝ :=
  match B.orbit x with
  | none => f (B.u x)
  | some P => f (P.1.reps_nonempty.some.1 0)

variable {B} {i : ℕ} {l : ℝ} {x z : X.S} {f : Q → ℝ}

theorem lev_of_lt (h : B.floor x < i) : B.lev i l x = 0 := if_pos h

theorem lev_of_gt (h : i < B.floor x) : B.lev i l x = 1 := (if_neg (not_lt.2 h.le)).trans (if_pos h)

theorem lev_of_eq (h : B.floor x = i) (hx : x ∉ B.punct) : B.lev i l x = Real.sigmoid (B.a x - l) := by
  rw [lev, if_neg (by omega), if_neg (by omega), if_neg fun h => hx (Or.inl h), if_neg fun h => hx (Or.inr h)]

theorem lev_of_pos (h : B.floor x = i) (hx : x ∈ B.posAll) : B.lev i l x = 1 := by
  rw [lev, if_neg (by omega), if_neg (by omega), if_pos hx]

/-- No point is a positive and a negative puncture. -/
theorem IsShape.disjoint_ends (hB : B.IsShape) : Disjoint B.posAll B.negAll := by
  have hfn := Set.disjoint_left.1 hB.free_nodal
  refine Set.disjoint_left.2 ?_
  rintro z (h | ⟨z', h⟩) (h' | ⟨z'', h'⟩)
  · exact Set.disjoint_left.1 hB.neg_pos h' h
  · exact hfn (Or.inr h) h'.mem_nodalPts.2
  · exact hfn (Or.inl (Or.inl h')) h.mem_nodalPts.1
  · have h1 := X.disjoint _ h.1 _ h'.1 z (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    have h2 := h.2
    have h3 := h'.2
    rcases Sym2.eq_iff.1 h1 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · rw [h5] at h2; omega
    · rw [h5] at h2; omega

theorem lev_of_neg (hB : B.IsShape) (h : B.floor x = i) (hx : x ∈ B.negAll) : B.lev i l x = 0 := by
  rw [lev, if_neg (by omega), if_neg (by omega), if_neg fun h => Set.disjoint_left.1 hB.disjoint_ends h hx, if_pos hx]

theorem rd_of_none (h : B.orbit x = none) : B.rd f x = f (B.u x) := by simp only [rd, h]

theorem rd_of_notMem (hB : B.IsShape) (h : x ∉ B.punct) : B.rd f x = f (B.u x) := rd_of_none ((hB.orbit_none x).2 h)

theorem rd_of_orbit {Γ : Set (EmbeddedLoop E Q)} (f : LoopFun Γ) {P : orbits H} (hz : B.orbit z = some P) {γ₀ γ : EmbeddedLoop E Q} (h0 : γ₀ ∈ Γ)
    (h1 : γ₀ ∈ P.1.reps) (hγ : γ ∈ P.1.reps) {q : Q} (hq : q ∈ range γ.1) : B.rd f.1 z = f.1 q := by
  have h2 : ∀ {γ' : EmbeddedLoop E Q}, γ' ∈ P.1.reps → ∀ p, p ∈ range γ'.1 → f.1 p = f.1 (γ₀.1 0) := fun {_} h p hp => by
    rw [range_eq_of_reps h1 h] at hp
    obtain ⟨s, rfl⟩ := hp
    exact f.2.2 γ₀ h0 s 0
  have h3 : B.rd f.1 z = f.1 (P.1.reps_nonempty.some.1 0) := by simp only [rd, hz]
  rw [h3, h2 P.1.reps_nonempty.some_mem _ ⟨0, rfl⟩, h2 hγ q hq]

theorem IsShape.exists_orbit (hB : B.IsShape) (hz : z ∈ B.punct) : ∃ P, B.orbit z = some P := by
  rcases ho : B.orbit z with _ | P
  · exact absurd hz ((hB.orbit_none z).1 ho)
  · exact ⟨P, rfl⟩

theorem exists_isSign (hz : z ∈ B.punct) : ∃ ε, B.IsSign z ε := hz.elim (fun h => ⟨1, Or.inl ⟨h, rfl⟩⟩) fun h => ⟨-1, Or.inr ⟨h, rfl⟩⟩

theorem IsSign.mem {ε : ℝ} (h : B.IsSign z ε) : z ∈ B.punct := h.elim (fun h => Or.inl h.1) fun h => Or.inr h.1

theorem IsSign.unique (hB : B.IsShape) {ε ε' : ℝ} (h : B.IsSign z ε) (h' : B.IsSign z ε') : ε = ε' := by
  rcases h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases h' with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
  · rfl
  · exact absurd h2 (Set.disjoint_left.1 hB.disjoint_ends h1)
  · exact absurd h1 (Set.disjoint_left.1 hB.disjoint_ends h2)
  · rfl

end BuildingData

/-! ## 2. The level at a puncture -/

section Punct

variable {X : NodedSurface} {κ : ℕ} {d ε : ℝ} {P : PeriodicOrbit E Q} {a : X.S → ℝ} {u : X.S → Q} {x : X.S}

/-- **At a puncture `ε a → ∞`.** -/
theorem tendsto_atTop_of_hasEnd [T2Space Q] (hε : IsEndSign ε) (hκ : 3 ≤ κ) (hd : 0 ≤ d) (ha : ∀ᶠ y in 𝓝[≠] x, ContinuousAt a y)
    (hu : ∀ᶠ y in 𝓝[≠] x, ContinuousAt u y) (h : X.HasEnd κ d ε P a u x) : Tendsto (fun y => ε * a y) (𝓝[≠] x) atTop := by
  obtain ⟨φ, hφ, c, γ, -, hr⟩ := h.exists_rep hε hd ha hu
  obtain ⟨s₀, hs₀⟩ := eventually_lt_of_end hκ hr.a_cls one_pos
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hεa : |ε| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hT := P.T_pos
  refine tendsto_atTop.2 fun K => ?_
  set s := max s₀ ((K + |c| + 1) / P.T) with hs
  have h1 : ∀ p : ℝ × ℝ, s ≤ p.1 → K ≤ ε * a (X.polar φ p) := fun p hp => by
    have h2 := hs₀ p ((le_max_left _ _).trans hp)
    have h3 : K + |c| + 1 ≤ P.T * p.1 := by
      have := (le_max_right s₀ ((K + |c| + 1) / P.T)).trans hp
      rw [div_le_iff₀ hT] at this; linarith
    have h4 : |ε * (a (X.polar φ p) - (ε * P.T * p.1 + c))| < 1 := by rw [abs_mul, hεa, one_mul]; exact h2
    have h5 : ε * (a (X.polar φ p) - (ε * P.T * p.1 + c)) = ε * a (X.polar φ p) - P.T * p.1 - ε * c := by linear_combination (-P.T * p.1) * hε2
    have h6 : |ε * c| = |c| := by rw [abs_mul, hεa, one_mul]
    have h7 := neg_abs_le (ε * c)
    rw [h5] at h4
    have := (abs_lt.1 h4).1
    linarith
  have h2 : ∀ᶠ w in 𝓝[≠] (0 : ℂ), K ≤ ε * a (φ.symm w) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (Real.exp_pos (-2 * Real.pi * s)))] with w hw hwr
    rw [mem_ball_zero_iff] at hwr
    have := h1 _ (areaPPre_fst_gt hw hwr).le
    rwa [NodedSurface.polar, expPolar_areaPPre hw] at this
  have hφt : Tendsto φ (𝓝[≠] x) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (φ.continuousAt hφ.1).tendsto
      rw [hφ.2.1] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (φ.open_source.mem_nhds hφ.1)] with y hy hys h0
      exact hy (φ.injOn hys hφ.1 (h0.trans hφ.2.1.symm))
  filter_upwards [hφt.eventually h2, nhdsWithin_le_nhds (φ.open_source.mem_nhds hφ.1)] with y h3 h4
  rwa [φ.left_inv h4] at h3

end Punct

namespace BuildingData

variable {X : NodedSurface} {B : BuildingData H X} {κ : ℕ} {δ : OrbitsStar H → ℝ} {i : ℕ} {l : ℝ} {x : X.S}

/-! ## 3. Continuity -/

section Continuity

variable [T2Space Q] (hB : B.IsBuilding κ δ) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o)
include hB hκ hδ

theorem IsBuilding.tendsto_sign {z : X.S} {ε : ℝ} (hz : B.IsSign z ε) : Tendsto (fun y => ε * B.a y) (𝓝[≠] z) atTop := by
  obtain ⟨P, hP⟩ := hB.exists_orbit hz.mem
  have h1 : ∀ᶠ y in 𝓝[≠] z, ContinuousAt B.a y ∧ ContinuousAt B.u y := (hB.eventually_punct z).mono fun y hy => hB.continuousAt hy.1
  rcases hz with ⟨hz, rfl⟩ | ⟨hz, rfl⟩
  · exact tendsto_atTop_of_hasEnd (Or.inl rfl) hκ (hδ _).le (h1.mono fun _ h => h.1) (h1.mono fun _ h => h.2) (hB.end_pos z hz P hP)
  · exact tendsto_atTop_of_hasEnd (Or.inr rfl) hκ (hδ _).le (h1.mono fun _ h => h.1) (h1.mono fun _ h => h.2) (hB.end_neg z hz P hP)

/-- **The level functions are continuous.** -/
theorem IsBuilding.continuous_lev (i : ℕ) (l : ℝ) : Continuous (B.lev i l) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hf : ∀ᶠ y in 𝓝 x, B.floor y = B.floor x := (IsLocallyConstant.iff_eventually_eq _).1 hB.floor_const x
  rcases lt_trichotomy (B.floor x) i with h | h | h
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hf] with y hy using (lev_of_lt (hy ▸ h)).symm
  swap
  · refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [hf] with y hy using (lev_of_gt (hy ▸ h)).symm
  by_cases hx : x ∈ B.punct
  · obtain ⟨ε, hε⟩ := B.exists_isSign hx
    have h1 := hB.tendsto_sign hκ hδ hε
    refine continuousAt_iff_punctured_nhds.2 ?_
    have h2 : ∀ᶠ y in 𝓝[≠] x, Real.sigmoid (B.a y - l) = B.lev i l y := by
      filter_upwards [hB.eventually_punct x] with y hy using (lev_of_eq (hy.2.2.trans h) hy.1).symm
    refine Tendsto.congr' h2 ?_
    rcases hε with ⟨hx, rfl⟩ | ⟨hx, rfl⟩
    · rw [lev_of_pos h hx]
      refine Real.tendsto_sigmoid_atTop.comp (tendsto_atTop_add_const_right _ _ ?_)
      simpa using h1
    · rw [lev_of_neg hB.isShape h hx]
      refine Real.tendsto_sigmoid_atBot.comp (tendsto_atBot_add_const_right _ _ ?_)
      refine (tendsto_neg_atTop_atBot.comp h1).congr fun y => ?_
      simp only [comp_apply]; ring
  · have h1 : ContinuousAt (fun y => Real.sigmoid (B.a y - l)) x :=
      analyticAt_sigmoid.continuousAt.comp ((hB.continuousAt hx).1.sub continuousAt_const)
    refine h1.congr ?_
    filter_upwards [hB.eventually_nhds hx] with y hy using (lev_of_eq (hy.2.trans h) hy.1).symm

/-- **The functions `f ∘ u` are continuous.** -/
theorem IsBuilding.continuous_rd {Γ : Set (EmbeddedLoop E Q)} (hΓ : B.HasLoops Γ) (f : LoopFun Γ) : Continuous (B.rd f.1) := by
  have hs := hB.isShape
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ B.punct
  · obtain ⟨P, hP⟩ := hB.exists_orbit hx
    obtain ⟨γ, h1, h2⟩ := hΓ x hx P hP
    refine continuousAt_iff_punctured_nhds.2 ?_
    refine Tendsto.congr' (f₁ := fun y => f.1 (B.u y)) ?_ ?_
    · filter_upwards [hB.eventually_punct x] with y hy using (rd_of_notMem hs hy.1).symm
    · rw [rd_of_orbit f hP h1 h2 h2 ⟨0, rfl⟩]
      refine tendsto_def.2 fun V hV => ?_
      obtain ⟨V', h3, h4, h5⟩ := _root_.mem_nhds_iff.1 hV
      refine (((hB.isRegular.isEndMapOf hs).eventually_mem hs hκ hδ hx hP h2 (h4.preimage f.2.1) ?_)).mono fun y hy => h3 hy
      rintro _ ⟨s, rfl⟩
      rw [mem_preimage, f.2.2 γ h1 s 0]; exact h5
  · have h1 : ContinuousAt (fun y => f.1 (B.u y)) x := f.2.1.continuousAt.comp (hB.continuousAt hx).2
    refine h1.congr ?_
    filter_upwards [hB.eventually_nhds hx] with y hy using (rd_of_notMem hs hy.1).symm

end Continuity

/-! ## 4. Stability by components -/

section Stable

variable [T2Space Q] [CompactSpace Q] (hB : B.IsBuilding κ δ) (hκ : 3 ≤ κ) (hδ : ∀ o, 0 < δ o)
  {Γ : Set (EmbeddedLoop E Q)} (hΓ : Γ.Finite) (hR : ∀ γ ∈ Γ, IsReebLoop H γ)
include hB hκ hδ hΓ hR

/-- **If all functions `f ∘ u` are constant on a component, its area is `0`**: `u` is constant, or has values in one periodic orbit. -/
theorem IsBuilding.area_eq_zero_of_rd (hc : ∀ f : LoopFun Γ, ∀ y ∈ connectedComponent x, B.rd f.1 y = B.rd f.1 x) : B.area x = 0 := by
  have hs := hB.isShape
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have hd := loopsApart_of_isReebLoop hR
  have hE := (hB.isRegular.isEndMapOf hs).isEndMap hs hκ hδ
  by_cases hemp : ∀ y ∈ connectedComponent x, y ∈ B.punct
  · -- this does not occur, but it is not needed
    refine (surfaceIntegral_congr hB.finite_punct (τ := fun _ => 0) fun y hy => ?_).trans (by simp [NodedSurface.surfaceIntegral, NodedSurface.chartIntegral])
    exact indicator_of_notMem (fun h => hy (hemp y h)) _
  push Not at hemp
  obtain ⟨p, hp, hpP⟩ := hemp
  have h1 : ∀ y ∈ connectedComponent x, y ∉ B.punct → ∀ f : LoopFun Γ, f.1 (B.u y) = f.1 (B.u p) := fun y hy hyP f => by
    exact (rd_of_notMem hs hyP).symm.trans (((hc f y hy).trans (hc f p hp).symm).trans (rd_of_notMem hs hpP))
  by_cases hconst : ∀ y ∈ connectedComponent x, y ∉ B.punct → B.u y = B.u p
  · refine (surfaceIntegral_congr hB.finite_punct (τ := fun _ => 0) fun y hy => ?_).trans (by simp [NodedSurface.surfaceIntegral, NodedSurface.chartIntegral])
    by_cases hyC : y ∈ connectedComponent x
    · rw [indicator_of_mem hyC]
      refine pullOm_eq_zero (om := H.om) (u := B.u) ?_
      have h2 : B.u =ᶠ[𝓝 y] fun _ => B.u p := by
        filter_upwards [isOpen_connectedComponent.mem_nhds hyC, hB.finite_punct.isClosed.isOpen_compl.mem_nhds hy] with w h3 h4 using hconst w h3 h4
      exact h2.mfderiv_eq.trans mfderiv_const
    · exact indicator_of_notMem hyC _
  push Not at hconst
  obtain ⟨y, hy, hyP, hne⟩ := hconst
  have key : ∀ w ∈ connectedComponent x, w ∉ B.punct → B.u w ≠ B.u p → ∃ γ ∈ Γ, B.u p ∈ range γ.1 ∧ B.u w ∈ range γ.1 := fun w hw hwP hwn => by
    by_contra hcon
    push Not at hcon
    obtain ⟨f, hf⟩ := exists_loopFun hΓ hd (Ne.symm hwn) hcon
    exact hf (h1 w hw hwP f).symm
  obtain ⟨γ, hγ, h2, -⟩ := key y hy hyP hne
  have h3 : ∀ w ∈ connectedComponent x \ B.punct, B.u w ∈ range γ.1 := fun w hw => by
    by_cases hwn : B.u w = B.u p
    · rw [hwn]; exact h2
    · obtain ⟨γ', hγ', h4, h5⟩ := key w hw.1 hw.2 hwn
      rcases hd γ hγ γ' hγ' with h6 | h6
      · rw [h6]; exact h5
      · exact absurd h4 (Set.disjoint_left.1 h6 h2)
  refine integral_eq_zero_of_orbit_homotopy (h := fun _ => B.u) hκ isClopen_connectedComponent hE ?_ (fun z hz => ?_) (fun _ _ => rfl) (hR γ hγ) h3
  · exact (hB.continuousOn_u.mono fun w hw => hw.2).comp continuousOn_snd fun q hq => hq.2
  · obtain ⟨P, hP⟩ := hB.exists_orbit hz.1
    obtain ⟨γ', hγ'⟩ := P.1.reps_nonempty
    refine ⟨γ', P.2.isReebLoop hγ', fun U hU hγU => ?_⟩
    exact ((hB.isRegular.isEndMapOf hs).eventually_mem hs hκ hδ hz.1 hP hγ' hU hγU).mono fun w hw _ => hw

/-- **A component which is not stable and on which all functions `f ∘ u` are constant is a trivial cylinder.** -/
theorem IsBuilding.isTrivialCyl_of_rd (hx : B.IsUnstable x) (hc : ∀ f : LoopFun Γ, ∀ y ∈ connectedComponent x, B.rd f.1 y = B.rd f.1 x) :
    B.IsTrivialCyl x := by
  by_contra h
  exact (hB.stable x h hx).ne' (hB.area_eq_zero_of_rd hκ hδ hΓ hR hc)

end Stable

/-- On a trivial cylinder on the floor `i` the level function is not constant. -/
theorem IsTrivialCyl.exists_lev_ne (h : B.IsTrivialCyl x) (hB : B.IsShape) (hi : B.floor x = i) (l : ℝ) :
    ∃ y ∈ connectedComponent x, B.lev i l y ≠ B.lev i l x := by
  obtain ⟨-, z, hz, z', hz', -, h1, -⟩ := h
  have h2 : z ∈ connectedComponent x := (h1.symm.subset (Or.inl rfl)).2
  have h3 : z' ∈ connectedComponent x := (h1.symm.subset (Or.inr rfl)).2
  have hfl : ∀ {y}, y ∈ connectedComponent x → B.floor y = i := fun hy =>
    (hB.floor_const.apply_eq_of_isPreconnected isPreconnected_connectedComponent hy mem_connectedComponent).trans hi
  by_contra hcon
  push Not at hcon
  have h4 := (hcon z h2).trans (hcon z' h3).symm
  rw [lev_of_pos (hfl h2) hz, lev_of_neg hB (hfl h3) hz'] at h4
  exact one_ne_zero h4

end BuildingData

end SFT
