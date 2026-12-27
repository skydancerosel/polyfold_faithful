import SFT.Perturbation.ProductPositionGerm
import SFT.Building.GluedCylinder

/-!
# Variations on some components of a building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 9.3, §18.3.

Let `U` be an open and closed set of points of the domain of a building, such that no nodal pair (without interface) has exactly one point in `U`; for example a trivial cylinder.

* `EndSystem.exists_indOp`: the restriction to `U` and the extension by `0`, as an sc-operator on functions.
* `indPar U`: the parameters with the constants and the phases of `m` at the ends in `U`, and `0` at the other ends.
* **`indZ`**: the elements `(n, h)` of the space of maps, cut off to `U`. **`mapOf_cut`**: `v₀ + indZ (v - v₀)` is `v` on `U` and `v₀` off `U`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

/-! ## 1. Functions -/

namespace EndSystem

variable {X : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ} {W : EndSystem X} {U : Set X.S}

theorem indicator_near (hU : IsClopen U) (f : X.S → F) (x : X.S) : (x ∈ U ∧ ∀ᶠ z in 𝓝 x, f z = U.indicator f z) ∨ (x ∉ U ∧ ∀ᶠ z in 𝓝 x, (0 : F) = U.indicator f z) := by
  by_cases hx : x ∈ U
  · refine Or.inl ⟨hx, ?_⟩
    filter_upwards [hU.isOpen.mem_nhds hx] with z hz using (indicator_of_mem hz f).symm
  · refine Or.inr ⟨hx, ?_⟩
    filter_upwards [hU.compl.isOpen.mem_nhds hx] with z hz using (indicator_of_notMem hz f).symm

/-- **The cut-off to an open and closed set** which contains with one point of a pair also the other one. -/
theorem indicator_mem (hU : IsClopen U) (hD : ∀ x y, s(x, y) ∈ W.D → (x ∈ U ↔ y ∈ U)) {f : X.S → F} (hf : f ∈ W.maps F ℓ hℓ m) : U.indicator f ∈ W.maps F ℓ hℓ m := by
  have hc : Continuous (U.indicator f) := continuous_iff_continuousAt.2 fun x => by
    rcases indicator_near hU f x with ⟨-, h⟩ | ⟨-, h⟩
    · exact hf.1.continuousAt.congr h
    · exact continuousAt_const.congr h
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  have hc' : ∀ x, ∀ᶠ y in 𝓝 x, ContinuousAt (U.indicator f) y := fun x => Eventually.of_forall fun y => hc.continuousAt
  have hc1 : ∀ x, ∀ᶠ y in 𝓝 x, ContinuousAt f y := fun x => Eventually.of_forall fun y => h1.continuousAt
  refine ⟨hc, fun x hx => ?_, fun x y hxy => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · by_cases h : x ∈ U
    · rw [indicator_of_mem h, h2 x hx]
    · exact indicator_of_notMem h _
  · by_cases h : x ∈ U
    · rw [indicator_of_mem h, indicator_of_mem ((hD x y hxy).1 h), h3 x y hxy]
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h ((hD x y hxy).2 h')]
  · refine (NodedSurface.isClassNear_iff_exists (W.w_nonneg m x) (hc' x)).2 ?_
    rcases indicator_near hU f x with ⟨hxU, h⟩ | ⟨hxU, h⟩
    · obtain ⟨φ, hφ, h6⟩ := (NodedSurface.isClassNear_iff_exists (W.w_nonneg m x) (hc1 x)).1 (h4 x hx)
      obtain ⟨s, hs⟩ := hφ.exists_polar_nhds h
      refine ⟨φ, hφ, ?_⟩
      rw [indicator_of_mem hxU]
      exact h6.congr (s₁ := s) fun p hp => (hs p hp).2
    · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
      obtain ⟨s, hs⟩ := hφ.exists_polar_nhds h
      exact ⟨φ, hφ, (EndClass.const (W.w_nonneg m x) (U.indicator f x)).congr (s₁ := s) fun p hp => (indicator_of_notMem hxU f).trans (hs p hp).2⟩
  · refine (NodedSurface.isHlocNear_iff (hc' x)).2 ?_
    rcases indicator_near hU f x with ⟨-, h⟩ | ⟨-, h⟩
    · exact NodedSurface.hloc_congr ((NodedSurface.isHlocNear_iff (hc1 x)).1 (h5 x hx)) h
    · exact NodedSurface.hloc_congr (NodedSurface.hloc_const 0) h

/-- **The cut-off as an sc-operator.** -/
theorem exists_indOp (hU : IsClopen U) (hD : ∀ x y, s(x, y) ∈ W.D → (x ∈ U ↔ y ∈ U)) (hℓ : 2 ≤ ℓ) :
    ∃ T : ScOperator (W.sp F ℓ hℓ) (W.sp F ℓ hℓ), ∀ m v y, W.ev F hℓ m y (T m v) = U.indicator (fun y => W.ev F hℓ m y v) y := by
  have key : ∀ (v : (W.sp F ℓ hℓ) 0) y, U.indicator (fun y => W.ev F hℓ 0 y) y v = U.indicator (fun y => W.ev F hℓ 0 y v) y := fun v y => by
    by_cases h : y ∈ U
    · rw [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h]; rfl
  obtain ⟨T, hT⟩ := exists_opTo (E := W.sp F ℓ hℓ) (W := W) (hℓ := hℓ) (U.indicator fun y => W.ev F hℓ 0 y) fun m v => by
    simp only [key, ev_toBase]
    exact indicator_mem hU hD (ev_mem v)
  exact ⟨T, fun m v y => by rw [hT, key]; simp only [ev_toBase]⟩

end EndSystem

/-! ## 2. The asymptotic constants, the phases and the maps -/

section Data

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)}

open Classical in
/-- The constant and the phase of `m` at the point `x`, if this is an end in `U`; otherwise `0`. -/
def PEnd.indAt (U : Set (NodedSurface.sigma Y).S) (a : PEnd B) (m : NPar B) : ℝ × ℝ := if a.pt ∈ U then (a.cst m, a.phase m) else 0

theorem PEnd.indAt_add (U : Set (NodedSurface.sigma Y).S) (a : PEnd B) (m m' : NPar B) : a.indAt U (m + m') = a.indAt U m + a.indAt U m' := by
  by_cases h : a.pt ∈ U
  · rw [indAt, indAt, indAt, if_pos h, if_pos h, if_pos h, a.cst_add', a.phase_add']; rfl
  · rw [indAt, indAt, indAt, if_neg h, if_neg h, if_neg h, add_zero]

theorem PEnd.indAt_smul (U : Set (NodedSurface.sigma Y).S) (a : PEnd B) (t : ℝ) (m : NPar B) : a.indAt U (t • m) = t • a.indAt U m := by
  by_cases h : a.pt ∈ U
  · rw [indAt, indAt, if_pos h, if_pos h, a.cst_smul, a.phase_smul]; rfl
  · rw [indAt, indAt, if_neg h, if_neg h, smul_zero]

/-- **The parameters with the constants and the phases of `m` at the ends in `U`**, and `0` at the other ends. -/
def indPar (U : Set (NodedSurface.sigma Y).S) : NPar B →ₗ[ℝ] NPar B where
  toFun m := (fun z => ((PEnd.indAt U (.inl z) m).1, (PEnd.indAt U (.inr (.inl z)) m).1, (PEnd.indAt U (.inl z) m).2, ((PEnd.indAt U (.inr (.inl z)) m).2 - (PEnd.indAt U (.inl z) m).2) / covOf B z.1.1),
    fun z => ((PEnd.indAt U (.inr (.inr z)) m).1, (PEnd.indAt U (.inr (.inr z)) m).2))
  map_add' m m' := by
    simp only [PEnd.indAt_add]
    refine Prod.ext (funext fun z => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))) rfl
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply]; ring
  map_smul' t m := by
    simp only [PEnd.indAt_smul]
    refine Prod.ext (funext fun z => Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))) rfl
    simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem cst_indPar (U : Set (NodedSurface.sigma Y).S) (m : NPar B) (a : PEnd B) : a.cst (indPar U m) = (a.indAt U m).1 := by rcases a with z | z | z <;> rfl

theorem phase_indPar (U : Set (NodedSurface.sigma Y).S) (m : NPar B) (a : PEnd B) : a.phase (indPar U m) = (a.indAt U m).2 := by
  rcases a with z | z | z
  · rfl
  · change (PEnd.indAt U (.inl z) m).2 + covOf B z.1.1 * (((PEnd.indAt U (.inr (.inl z)) m).2 - (PEnd.indAt U (.inl z) m).2) / covOf B z.1.1) = _
    rw [mul_div_cancel₀ _ (covOf_ne_zero _)]; ring
  · rfl

variable (hB : B.IsBuilding 3 (δ.δ 0).δ) {U : Set (NodedSurface.sigma Y).S}

variable (B) in
/-- `U` is open and closed, and the nodal points in `U` are punctures: no nodal pair without interface has a point in `U`. -/
structure IsCutSet (U : Set (NodedSurface.sigma Y).S) : Prop where
  clopen : IsClopen U
  node : ∀ x ∈ U, x ∈ (NodedSurface.sigma Y).nodalPts → x ∈ B.punct

theorem IsCutSet.pair (hU : IsCutSet B U) (x y : (NodedSurface.sigma Y).S) (h : s(x, y) ∈ (endSystem δ hB).D) : (x ∈ U ↔ y ∈ U) :=
  ⟨fun hx => absurd (hU.node x hx ⟨_, h.1, Sym2.mem_mk_left _ _⟩) (h.2 x (Sym2.mem_mk_left _ _)), fun hy => absurd (hU.node y hy ⟨_, h.1, Sym2.mem_mk_right _ _⟩) (h.2 y (Sym2.mem_mk_right _ _))⟩

/-- **The trivial cylinders** satisfy the condition. -/
theorem isCut_cyl {x₀ : (NodedSurface.sigma Y).S} (ht : B.IsTrivialCyl x₀) : IsCutSet B (connectedComponent x₀) := by
  refine ⟨isClopen_connectedComponent, fun x hx hn => ?_⟩
  obtain ⟨-, z, hz, z', hz', -, hsp, -⟩ := id ht
  have h2 : x ∈ B.special ∩ connectedComponent x₀ := ⟨Or.inr hn, hx⟩
  rw [hsp] at h2
  rcases h2 with rfl | h2
  · exact Or.inl hz
  · rw [mem_singleton_iff.1 h2]; exact Or.inr hz'

variable {hB} (hU : IsCutSet B U)

/-- **The cut-off to `U` on the space of maps.** -/
def indZ (N : ℕ) : ScOperator (ZSp δ hB N) (ZSp δ hB N) :=
  letI := hB.fintypeFree
  ScOperator.prodMap (ScOperator.ofConst (LinearMap.toContinuousLinearMap (indPar U))) (EndSystem.exists_indOp (F := ℝ × RN N) hU.clopen (hU.pair hB) (by norm_num)).choose

variable {N : ℕ}

theorem par_indZ (v : (ZSp δ hB N) 0) : ZSp.par (indZ hU N 0 v) = indPar U (ZSp.par v) := rfl

theorem ev_indZ (v : (ZSp δ hB N) 0) (y : (NodedSurface.sigma Y).S) :
    (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 y (ZSp.rest (indZ hU N 0 v)) = U.indicator (fun y => (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 y (ZSp.rest v)) y :=
  (EndSystem.exists_indOp (F := ℝ × RN N) hU.clopen (hU.pair hB) (by norm_num)).choose_spec 0 (ZSp.rest v) y

/-- The disc of an end lies in `U` or off `U`. -/
theorem mem_cylDisc_iff (hU : IsClopen U) (𝔅 : BuildingDisks B) {z x : (NodedSurface.sigma Y).S} (hz : z ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts) (hx : x ∈ (𝔅.chart z).symm '' closedBall 0 1) : x ∈ U ↔ z ∈ U := by
  have h3 : IsPreconnected ((𝔅.chart z).symm '' closedBall 0 1) := (convex_closedBall (0 : ℂ) 1).isPreconnected.image _ ((𝔅.chart z).continuousOn_symm.mono (𝔅.isHolChart hz).2)
  exact ⟨fun h => h3.subset_isClopen hU ⟨_, hx, h⟩ (𝔅.mem_disc hz), fun h => h3.subset_isClopen hU ⟨_, 𝔅.mem_disc hz, h⟩ hx⟩

/-- **The map `v₀ + 1_U (v - v₀)`** is `v` on `U` and `v₀` off `U`. -/
theorem mapOf_cut (𝔅 : BuildingDisks B) (L : BaseLoops B N) (v₀ v : (ZSp δ hB N) 0) (x : (NodedSurface.sigma Y).S) :
    (x ∈ U → mapOf δ 𝔅 L hB (v₀ + indZ hU N 0 (v - v₀)) x = mapOf δ 𝔅 L hB v x) ∧ (x ∉ U → mapOf δ 𝔅 L hB (v₀ + indZ hU N 0 (v - v₀)) x = mapOf δ 𝔅 L hB v₀ x) := by
  have r1 : ZSp.rest (v - v₀) = ZSp.rest v - ZSp.rest v₀ := rfl
  have p1 : ZSp.par (v - v₀) = ZSp.par v - ZSp.par v₀ := rfl
  have key : ∀ w : (ZSp δ hB N) 0, (x ∈ U → (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 x (ZSp.rest w) = (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 x (ZSp.rest (v₀ + indZ hU N 0 (v - v₀))) →
      (∀ a : PEnd B, a.pt ∈ U → a.cst (ZSp.par (v₀ + indZ hU N 0 (v - v₀))) = a.cst (ZSp.par w) ∧ a.phase (ZSp.par (v₀ + indZ hU N 0 (v - v₀))) = a.phase (ZSp.par w)) → mapOf δ 𝔅 L hB (v₀ + indZ hU N 0 (v - v₀)) x = mapOf δ 𝔅 L hB w x) ∧
      (x ∉ U → (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 x (ZSp.rest w) = (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 x (ZSp.rest (v₀ + indZ hU N 0 (v - v₀))) →
      (∀ a : PEnd B, a.pt ∉ U → a.cst (ZSp.par (v₀ + indZ hU N 0 (v - v₀))) = a.cst (ZSp.par w) ∧ a.phase (ZSp.par (v₀ + indZ hU N 0 (v - v₀))) = a.phase (ZSp.par w)) → mapOf δ 𝔅 L hB (v₀ + indZ hU N 0 (v - v₀)) x = mapOf δ 𝔅 L hB w x) := fun w => by
    have aux : ∀ T : Prop, ((x ∈ U) = T) → (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 x (ZSp.rest w) = (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 x (ZSp.rest (v₀ + indZ hU N 0 (v - v₀))) →
        (∀ a : PEnd B, ((a.pt ∈ U) = T) → a.cst (ZSp.par (v₀ + indZ hU N 0 (v - v₀))) = a.cst (ZSp.par w) ∧ a.phase (ZSp.par (v₀ + indZ hU N 0 (v - v₀))) = a.phase (ZSp.par w)) → mapOf δ 𝔅 L hB (v₀ + indZ hU N 0 (v - v₀)) x = mapOf δ 𝔅 L hB w x := fun T hT he hp => by
      rw [mapOf_eq, mapOf_eq, he]
      refine congrArg _ ?_
      by_cases h : ∃ z ∈ B.punct, x ∈ (𝔅.chart z).symm '' closedBall 0 1
      · obtain ⟨z, hz, h1⟩ := h
        obtain ⟨a, rfl⟩ := PEnd.exists_pt hz
        obtain ⟨h4, h5⟩ := hp a ((propext (mem_cylDisc_iff hU.clopen 𝔅 (Or.inl hz) h1)).symm.trans hT)
        rw [stdMap_of_mem hB _ h1, stdMap_of_mem hB _ h1]
        simp only [endPart, h4, h5]
      · rw [stdMap_of_notMem _ fun z hz h1 => h ⟨z, hz, h1⟩, stdMap_of_notMem _ fun z hz h1 => h ⟨z, hz, h1⟩]
    exact ⟨fun h he hp => aux True (eq_true h) he fun a ha => hp a (of_eq_true ha), fun h he hp => aux False (eq_false h) he fun a ha => hp a (of_eq_false ha)⟩
  refine ⟨fun h => (key v).1 h ?_ fun a ha => ?_, fun h => (key v₀).2 h ?_ fun a ha => ?_⟩
  · rw [rest_add, map_add, ev_indZ, indicator_of_mem h, r1, map_sub]; abel
  · rw [par_add, par_indZ, a.cst_add', a.phase_add', cst_indPar, phase_indPar, PEnd.indAt, if_pos ha, p1, sub_eq_add_neg, ← neg_one_smul ℝ (ZSp.par v₀), a.cst_add', a.phase_add', a.cst_smul, a.phase_smul]
    constructor <;> simp only [smul_eq_mul] <;> ring
  · rw [rest_add, map_add, ev_indZ, indicator_of_notMem h, add_zero]
  · rw [par_add, par_indZ, a.cst_add', a.phase_add', cst_indPar, phase_indPar, PEnd.indAt, if_neg ha]
    exact ⟨add_zero _, add_zero _⟩

end Data

end SFT
