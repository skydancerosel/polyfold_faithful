import SFT.Perturbation.SameShapeClass
import SFT.Perturbation.PieceLimitsTrivial

/-!
# The punctures of a building near the centre and the chains of the centre

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3.

* `IsNearCentre`: conditions on a point `x` of the chart `X`; **`exists_nearCentre`**: they hold near the centre.
* `Reaches`: a puncture of the building `x` comes from a puncture of a class.
* **`IsNearCentre.reaches`**, `IsNearCentre.mem_end`: the punctures and ends which are met by a connected set.
* **`IsNearCentre.reaches_joined`**: a class which is closed under all interface pairs is closed under chains in the building `x`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}
  {p : Building H 3 (δ.δ 0).δ} [p.Partition] {X : ChartData δ} {Xb : p.floorPieces → ChartData δ} {Φ : Building.Iso p (X.glued X.center X.center_mem)} {Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)}

/-! ## 1. Punctures in the domain -/

section Punct

variable {x : X.Sp 0} (hx : x ∈ X.O)

theorem punct_notMem_disc {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) (hd : z ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1)) {e : Ends X.B} (he : e ∈ (endPairs X.B (gluePar x.1) univ).A) (h0 : (endPairs X.B (gluePar x.1) univ).c e ≠ 0) :
    z ∉ X.𝓕.𝔅.ends.D e := fun h => by
  have h1 := (punct_shallow (ε₀ := 0) hz hd).2 e he h0 h
  rw [zero_mul] at h1
  exact absurd h1 (norm_nonneg _).not_gt

/-- The projection is injective at the punctures. -/
theorem eq_of_pr_eq_punct {z y : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) (hd : z ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1)) (hd' : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1)) (h : X.pr x z = X.pr x y) : z = y := by
  have hG := isEndGluing_proj (𝔅 := X.𝓕.𝔅) X.hB (X.𝓕.agrees_parO x) (gluePart_univ (gluePar x.1))
  have h1 := dom_ends (𝔅 := X.𝓕.𝔅) X.hB (gluePart_univ (gluePar x.1))
  rw [univ_inter] at h1
  rcases (hG.eq_iff z (h1 ▸ hd) y (h1 ▸ hd')).1 h with h2 | ⟨e, he, h0, h2, -⟩
  · exact h2
  · exact absurd h2.1 (punct_notMem_disc hz hd he h0)

theorem punct_at_eq_zero {z : (NodedSurface.sigma X.Y).S} (hd : z ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1)) (hz : z ∈ (NodedSurface.sigma X.Y).nodalPts) : (gluePar x.1).at' z = 0 := (MultiDisks.nodal_mem_dom_iff hz).1 hd

variable (P : (NodedSurface.sigma X.Y).S → Prop)

/-- **The puncture `t` of the building `x` comes from a puncture in `P`.** -/
def Reaches (x : X.Sp 0) (hx : x ∈ X.O) (P : (NodedSurface.sigma X.Y).S → Prop) (t : (X.glued x hx).dom.S) : Prop := ∃ z ∈ X.B.punct, z ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1) ∧ X.pr x z = t ∧ P z

end Punct

/-! ## 2. Points near the centre -/

/-- The conditions on `x`: the constants of the necks are small, the thin sets do not lie deep in the necks, and the parts of the building have the areas of the parts of the centre. -/
structure IsNearCentre (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) (σ ε₀ : ℝ) (x : X.Sp 0) (hx : x ∈ X.O) : Prop where
  sep : IsSeparated Φ Φb (baseRad σ * 5 ^ 3) ε₀
  small : ∀ e ∈ (endPairs X.B (gluePar x.1) univ).A, ‖(gluePar x.1).at' e.1‖ < ε₀ ^ 2
  shallow : ∀ i ≤ 4, ∀ e, thinSet Φ Φb σ i e ⊆ shallowDom X.𝓕.𝔅.ends (endPairs X.B (gluePar x.1) univ) ε₀
  area : SameAreas (X.𝓕.agrees_parO x) H X.B.u (X.glued x hx).data.u

theorem punctRim_subset (σ : ℝ) : punctRim Φ Φb (baseRad σ * 5 ^ 3) ⊆ ⋃ e, thinSet Φ Φb σ 3 e := by
  rintro _ h'
  obtain ⟨e, ζ, h, rfl⟩ := mem_iUnion.1 h'
  have h1 : 0 < baseRad σ * 5 ^ 3 := mul_pos (baseRad_pos σ) (by norm_num)
  rw [mem_sphere_zero_iff_norm] at h
  exact mem_iUnion.2 ⟨e, ζ, ⟨by rw [h]; linarith, by rw [h]; linarith⟩, rfl⟩

theorem shallow_dom {x : X.Sp 0} {ε₀ : ℝ} {y : (NodedSurface.sigma X.Y).S} (h : y ∈ shallowDom X.𝓕.𝔅.ends (endPairs X.B (gluePar x.1) univ) ε₀) : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar x.1) := by
  have h1 := h.1
  rw [dom_ends (𝔅 := X.𝓕.𝔅) X.hB (gluePart_univ (gluePar x.1))] at h1
  exact h1.2

namespace IsNearCentre

variable {σ ε₀ : ℝ} {x : X.Sp 0} {hx : x ∈ X.O} (hN : IsNearCentre Φ Φb σ ε₀ x hx) {P : (NodedSurface.sigma X.Y).S → Prop}
include hN

theorem subset (hP : IsPunctClass x P) {M : Set (X.glued x hx).dom.S} (hM : IsPreconnected M) (hV : ∀ e, Disjoint M (X.pr x '' thinSet Φ Φb σ 3 e))
    (h : ∃ q ∈ shallowDom X.𝓕.𝔅.ends (endPairs X.B (gluePar x.1) univ) ε₀, q ∈ punctSet Φ Φb (baseRad σ * 5 ^ 3) P ∧ X.pr x q ∈ M) :
    ∀ q ∈ shallowDom X.𝓕.𝔅.ends (endPairs X.B (gluePar x.1) univ) ε₀, X.pr x q ∈ M → q ∈ punctSet Φ Φb (baseRad σ * 5 ^ 3) P := by
  refine subset_punctSet hN.sep hx hN.small hP hM (fun y _ hy hyM => ?_) h
  obtain ⟨e, he⟩ := mem_iUnion.1 (punctRim_subset σ hy)
  exact disjoint_left.1 (hV e) hyM (mem_image_of_mem _ he)

theorem reaches_of (hP : IsPunctClass x P) {M : Set (X.glued x hx).dom.S} (hM : IsPreconnected M) (hV : ∀ e, Disjoint M (X.pr x '' thinSet Φ Φb σ 3 e))
    (h : ∃ q ∈ shallowDom X.𝓕.𝔅.ends (endPairs X.B (gluePar x.1) univ) ε₀, q ∈ punctSet Φ Φb (baseRad σ * 5 ^ 3) P ∧ X.pr x q ∈ M) {t : (X.glued x hx).dom.S} (ht : t ∈ M) (htp : t ∈ (X.glued x hx).data.punct) : Reaches x hx P t := by
  obtain ⟨z, ⟨h1, h2⟩, rfl⟩ := (punct_glued (hp := hx)).subset htp
  exact ⟨z, h1, h2, rfl, of_mem_punctSet hP hN.sep.t_lt h1 (hN.subset hP hM hV h z (punct_shallow (Or.inl h1) h2) ht)⟩

/-- A set which meets the inner thin set at an end of the class. -/
theorem exists_start {M : Set (X.glued x hx).dom.S} {e : chartEnds Xb} (he : P (placeOf Φ Φb e.1)) (h : (X.pr x '' thinSet Φ Φb σ 1 e ∩ M).Nonempty) :
    ∃ q ∈ shallowDom X.𝓕.𝔅.ends (endPairs X.B (gluePar x.1) univ) ε₀, q ∈ punctSet Φ Φb (baseRad σ * 5 ^ 3) P ∧ X.pr x q ∈ M := by
  obtain ⟨_, ⟨y, hy, rfl⟩, h1⟩ := h
  refine ⟨y, hN.shallow 1 (by norm_num) e hy, ?_, h1⟩
  obtain ⟨ζ, h2, rfl⟩ := hy
  refine Or.inr (mem_iUnion₂.2 ⟨e, he, ζ, mem_ball_zero_iff.2 (h2.2.trans ?_), rfl⟩)
  have := baseRad_pos σ
  linarith

/-- **The punctures in a connected set** which avoids the thin sets of index `3` and meets an end of the class come from punctures of the class. -/
theorem reaches (hP : IsPunctClass x P) {M : Set (X.glued x hx).dom.S} (hM : IsPreconnected M) (hV : ∀ e, Disjoint M (X.pr x '' thinSet Φ Φb σ 3 e)) {e : chartEnds Xb} (he : P (placeOf Φ Φb e.1))
    (h : (X.pr x '' thinSet Φ Φb σ 1 e ∩ M).Nonempty) {t : (X.glued x hx).dom.S} (ht : t ∈ M) (htp : t ∈ (X.glued x hx).data.punct) : Reaches x hx P t := hN.reaches_of hP hM hV (hN.exists_start he h) ht htp

/-- **The ends which are met by such a set** belong to the class. -/
theorem mem_end (hσ : 0 ≤ σ) (hP : IsPunctClass x P) {M : Set (X.glued x hx).dom.S} (hM : IsPreconnected M) (hV : ∀ e, Disjoint M (X.pr x '' thinSet Φ Φb σ 3 e)) {e e' : chartEnds Xb} (he : P (placeOf Φ Φb e.1))
    (h : (X.pr x '' thinSet Φ Φb σ 1 e ∩ M).Nonempty) (h' : (X.pr x '' thinSet Φ Φb σ 1 e' ∩ M).Nonempty) : P (placeOf Φ Φb e'.1) := by
  obtain ⟨_, ⟨y, hy, rfl⟩, h1⟩ := h'
  have h2 := hN.subset hP hM hV (hN.exists_start he h) y (hN.shallow 1 (by norm_num) e' hy) h1
  obtain ⟨ζ, h3, rfl⟩ := hy
  exact of_disk_mem_punctSet hN.sep.t_lt (h3.2.trans (baseRad_le hσ (by norm_num))).le h2

variable [CompactSpace Q]

omit hN in
theorem mem_punctSet {t : ℝ} (ht : 0 < t) {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ X.B.punct) (h : P z) : z ∈ punctSet Φ Φb t P := by
  by_cases h1 : X.B.IsTrivialCyl z
  · exact Or.inl ⟨h1, z, hz, mem_connectedComponent, h⟩
  · obtain ⟨e, rfl⟩ := exists_place Φ Φb hz h1
    exact Or.inr (mem_iUnion₂.2 ⟨e, h, 0, mem_ball_zero_iff.2 (by rwa [norm_zero]), congrArg (placeOf Φ Φb) (diskPt_zero e)⟩)

/-- The trivial cylinders of the building `x` do not meet the thin sets. -/
theorem disjoint_trivial {t : (X.glued x hx).dom.S} (ht : (X.glued x hx).data.IsTrivialCyl t) {i : ℕ} (hi : i ≤ 4) (e : chartEnds Xb) : Disjoint (connectedComponent t) (X.pr x '' thinSet Φ Φb σ i e) := by
  have : LocallyConnectedSpace (X.glued x hx).dom.S := ChartedSpace.locallyConnectedSpace E2 _
  rw [disjoint_left]
  rintro _ h1 ⟨y, hy, rfl⟩
  have h2 : IsClopen (connectedComponent t) := ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  obtain ⟨W, hW, h3⟩ := exists_clopen_lift (X.𝓕.agrees_parO x) h2
  have h4 := (ChartData.trivial_iff_glued hx hN.area hW h2 h3).1 (fun ζ hζ => ht.of_mem hζ) y ((h3 y (shallow_dom (hN.shallow i hi e hy))).1 h1)
  obtain ⟨ζ, -, rfl⟩ := hy
  exact placeOf_not_trivial Φ Φb _ h4

/-- **A class which is closed under all interface pairs** is closed under the chains in the building `x`. -/
theorem reaches_joined (hP : IsPunctClass x P) (hP' : ∀ z z', X.B.IsIface z z' ∨ X.B.IsIface z' z → P z → P z') {t t' : (X.glued x hx).dom.S} (ht : Reaches x hx P t) (h : CylJoined (X.glued x hx).data t t') : Reaches x hx P t' := by
  induction h with
  | refl => exact ht
  | @tail t₁ t₂ _ h ih =>
    obtain ⟨z, h1, h2, h3, h4⟩ := ih
    rcases h with h | h
    · have h5 : ∃ z₁ z₂, (X.B.IsIface z₁ z₂ ∨ X.B.IsIface z₂ z₁) ∧ (gluePar x.1).at' z₁ = 0 ∧ X.pr x z₁ = t₁ ∧ X.pr x z₂ = t₂ := by
        rcases h with h | h
        · obtain ⟨z₁, z₂, a1, a2, a3, a4⟩ := ((shapes hx).1.glue_isIface (X.𝓕.agrees_parO x) (shapes hx).2).1 h
          exact ⟨z₁, z₂, Or.inl a1, a2, a3, a4⟩
        · obtain ⟨z₁, z₂, a1, a2, a3, a4⟩ := ((shapes hx).1.glue_isIface (X.𝓕.agrees_parO x) (shapes hx).2).1 h
          exact ⟨z₂, z₁, Or.inr a1, ((gluePar x.1).at_eq_of_mem_nodes a1.1).symm.trans a2, a4, a3⟩
      obtain ⟨z₁, z₂, a1, a2, a3, a4⟩ := h5
      have a5 : s(z₁, z₂) ∈ (NodedSurface.sigma X.Y).nodes := a1.elim (fun h => h.1) fun h => Sym2.eq_swap ▸ h.1
      obtain ⟨a6, a7⟩ := mem_core_of_nodes (𝒟 := X.𝓕.𝔅.𝒟) a5 a2
      obtain rfl := eq_of_pr_eq_punct (Or.inl h1) h2 (MultiDisks.core_subset_dom a6) (h3.trans a3.symm)
      exact ⟨z₂, a1.elim (fun h => Or.inr (Or.inr ⟨_, h⟩)) fun h => Or.inl (Or.inr ⟨_, h⟩), MultiDisks.core_subset_dom a7, a4, hP' z z₂ a1 h4⟩
    · have h5 : (X.glued x hx).data.IsTrivialCyl t₁ ∧ t₂ ∈ connectedComponent t₁ ∧ t₂ ∈ (X.glued x hx).data.punct := by
        rcases h with h | h
        · exact ⟨h.2.2.2, h.2.2.1, Or.inl h.2.1⟩
        · exact ⟨h.2.2.2.of_mem h.2.2.1, connectedComponent_eq h.2.2.1 ▸ mem_connectedComponent, Or.inr h.1⟩
      exact hN.reaches_of hP isPreconnected_connectedComponent (fun e => hN.disjoint_trivial h5.1 (by norm_num) e) ⟨z, punct_shallow (Or.inl h1) h2, mem_punctSet hN.sep.t_pos h1 h4, h3 ▸ mem_connectedComponent⟩ h5.2.1 h5.2.2

end IsNearCentre

/-! ## 3. The conditions hold near the centre -/

theorem exists_thinCompact {σ : ℝ} (hσ : 0 ≤ σ) : ∃ K : Set (NodedSurface.sigma X.Y).S, IsCompact K ∧ (∀ y ∈ K, y ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts) ∧ ∀ i ≤ 4, ∀ e, thinSet Φ Φb σ i e ⊆ K := by
  have ht := baseRad_pos σ
  have hr : ∀ i : ℕ, 0 < baseRad σ * 5 ^ i := fun i => mul_pos ht (by positivity)
  set A : Fin 5 × chartEnds Xb → Set ℂ := fun i => {ζ | baseRad σ * 5 ^ (i.1 : ℕ) / 2 ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ 2 * (baseRad σ * 5 ^ (i.1 : ℕ))} with hA
  have hAc : ∀ i, IsCompact (A i) := fun i => (isCompact_closedBall (0 : ℂ) (2 * (baseRad σ * 5 ^ (i.1 : ℕ)))).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) fun ζ h => mem_closedBall_zero_iff.2 h.2
  have hA1 : ∀ i, ∀ ζ ∈ A i, ‖ζ‖ < 1 ∧ ζ ≠ 0 := fun i ζ h => ⟨h.2.trans_lt (baseRad_le hσ (by have := i.1.2; omega)), fun h0 => by
    have := h.1; rw [h0, norm_zero] at this; have := hr i.1; linarith⟩
  have h1 : IsCompact (⋃ i, (fun ζ => placeOf Φ Φb (diskPt i.2 ζ)) '' A i) := isCompact_iUnion fun i => (hAc i).image_of_continuousOn ((continuousOn_place i.2).mono fun ζ h => mem_closedBall_zero_iff.2 (hA1 i ζ h).1.le)
  have h2 : ∀ y ∈ ⋃ i, (fun ζ => placeOf Φ Φb (diskPt i.2 ζ)) '' A i, y ∉ X.B.punct ∪ (NodedSurface.sigma X.Y).nodalPts := fun y hy => by
    obtain ⟨i, ζ, h, rfl⟩ := mem_iUnion.1 hy
    exact placeOf_notMem Φ Φb (diskPt_notMem i.2 (hA1 i ζ h).1 (hA1 i ζ h).2)
  refine ⟨_, h1, h2, fun i hi e => ?_⟩
  rintro _ ⟨ζ, h, rfl⟩
  exact mem_iUnion.2 ⟨(⟨i, by omega⟩, e), ζ, ⟨h.1.le, h.2.le⟩, rfl⟩

/-- The constants of the necks tend to `0` at the centre. -/
theorem eventually_at_lt {z : (NodedSurface.sigma X.Y).S} (hz : z ∈ (NodedSurface.sigma X.Y).nodalPts) {η : ℝ} (hη : 0 < η) : ∀ᶠ x : X.Sp 0 in 𝓝 X.center, ‖(gluePar x.1).at' z‖ < η := by
  obtain ⟨c, z⟩ := z
  have hz' : z ∈ nodalPts (X.Y c) := nodal_piece.1 hz
  have t0 : Tendsto (fun x : X.Sp 0 => x.1) (𝓝 X.center) (𝓝 X.center.1) := continuous_fst.continuousAt
  have t1 := (tendsto_gluePar (mem_glueDom X.center_mem) c).comp t0
  have t2 : Tendsto (fun x : X.Sp 0 => (gluePar x.1 c).at' ⟨z, hz'⟩) (𝓝 X.center) (𝓝 ((gluePar X.center.1 c).at' ⟨z, hz'⟩)) := ((continuous_apply _).comp continuous_subtype_val).continuousAt.tendsto.comp t1
  have t3 : (gluePar X.center.1 c).at' ⟨z, hz'⟩ = 0 := by
    have h := X.toFam.gluePar_center_zero
    change (gluePar X.toFam.center.1 c).at' _ = 0
    rw [h]; rfl
  rw [t3] at t2
  have t4 := t2.norm
  rw [norm_zero] at t4
  filter_upwards [t4.eventually_lt_const hη] with x hx
  rwa [MultiPar.at_mk (gluePar x.1) ⟨z, hz'⟩]

/-- **The conditions hold near the centre**, for large `σ`. -/
theorem exists_nearCentre (hX : X.AreaNear) (Φ : Building.Iso p (X.glued X.center X.center_mem)) (Φb : ∀ b, Building.Iso (p.piece b) ((Xb b).glued (Xb b).center (Xb b).center_mem)) :
    ∀ᶠ σ : ℝ in atTop, ∃ ε₀, ∀ᶠ x in 𝓝 X.center, ∀ hx : x ∈ X.O, IsNearCentre Φ Φb σ ε₀ x hx := by
  have hfin : Finite (Ends X.B) := (X.hB.finite_punct.union (NodedSurface.sigma X.Y).finite_nodalPts).to_subtype
  have hc : ∀ e : chartEnds Xb, ContinuousAt (fun ζ => placeOf Φ Φb (diskPt e ζ)) 0 := fun e => (continuousOn_place e).continuousAt (closedBall_mem_nhds _ one_pos)
  have h0 : ∀ e : chartEnds Xb, placeOf Φ Φb (diskPt e 0) = placeOf Φ Φb e.1 := fun e => congrArg _ (diskPt_zero e)
  have hself : ∀ e : Ends X.B, e.1 ∈ X.𝓕.𝔅.ends.D e := fun e => mem_ends_symm.2 ⟨0, by rw [norm_zero]; exact one_pos, chart_symm_zero_of e.2⟩
  have hopen : ∀ e : Ends X.B, IsOpen (X.𝓕.𝔅.ends.D e) := fun e => (isTop_ends (𝔅 := X.𝓕.𝔅) univ).isOpen e trivial
  -- the radius of the discs at the ends of the pieces
  have h1 : ∀ e : chartEnds Xb, ∀ᶠ ζ in 𝓝 (0 : ℂ), placeOf Φ Φb (diskPt e ζ) ∈ X.𝓕.𝔅.ends.D (endOf Φ Φb e) := fun e => (hc e).eventually ((hopen _).mem_nhds ((h0 e).symm ▸ hself (endOf Φ Φb e) : placeOf Φ Φb (diskPt e 0) ∈ _))
  obtain ⟨r₁, hr₁, h2⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 h1)
  have h3 : Tendsto (fun σ : ℝ => baseRad σ * 5 ^ 3) atTop (𝓝 0) := by
    have h4 : (fun σ : ℝ => baseRad σ * 5 ^ 3) = fun σ => 1 / 100 * Real.exp (-σ) := funext fun σ => by
      unfold baseRad
      rw [Real.exp_neg]
      have := (Real.exp_pos σ).ne'
      field_simp; norm_num
    rw [h4]
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (1 / 100 : ℝ))
  filter_upwards [h3.eventually_lt_const hr₁, h3.eventually_lt_const one_pos, eventually_ge_atTop 0] with σ h4 h5 hσ
  have ht : 0 < baseRad σ * 5 ^ 3 := mul_pos (baseRad_pos σ) (by norm_num)
  have h6 : ∀ e : chartEnds Xb, ∀ᶠ w in 𝓝 (0 : ℂ), ∃ ζ : ℂ, ‖ζ‖ < baseRad σ * 5 ^ 3 ∧ placeOf Φ Φb (diskPt e ζ) = (X.𝓕.𝔅.chart (placeOf Φ Φb e.1)).symm w := fun e => by
    have a1 : IsOpen ((fun ζ => placeOf Φ Φb (diskPt e ζ)) '' ball 0 (baseRad σ * 5 ^ 3)) := by
      have a2 := (isOpenEmbedding_placeOf Φ Φb).isOpenMap _ (isOpen_diskPt e (ball_subset_closedBall.trans (closedBall_subset_closedBall h5.le)) isOpen_ball)
      rwa [image_image] at a2
    have a3 := X.𝓕.𝔅.isHolChart (endOf Φ Φb e).2
    have a4 : (X.𝓕.𝔅.chart (placeOf Φ Φb e.1)).symm 0 = placeOf Φ Φb e.1 := chart_symm_zero_of (endOf Φ Φb e).2
    have a5 : ContinuousAt (X.𝓕.𝔅.chart (placeOf Φ Φb e.1)).symm 0 := (X.𝓕.𝔅.chart (placeOf Φ Φb e.1)).continuousAt_symm (a3.2 (mem_closedBall_zero_iff.2 (by rw [norm_zero]; exact zero_le_one)))
    have a6 := a5.eventually (a1.mem_nhds (by rw [a4]; exact ⟨0, mem_ball_self ht, h0 e⟩))
    filter_upwards [a6] with w hw
    obtain ⟨ζ, a7, a8⟩ := hw
    exact ⟨ζ, mem_ball_zero_iff.1 a7, a8⟩
  obtain ⟨r₂, hr₂, h7⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_all.2 h6)
  have hε : 0 < min r₂ 1 := lt_min hr₂ one_pos
  refine ⟨min r₂ 1, ?_⟩
  have hsep : IsSeparated Φ Φb (baseRad σ * 5 ^ 3) (min r₂ 1) :=
  { t_pos := ht, t_lt := h5, ε_pos := hε, ε_le := min_le_right _ _
    sub := fun e ζ hζ => h2 ζ (mem_ball_zero_iff.2 (hζ.trans_lt h4)) e
    sup := fun e y hy h8 => by
      obtain ⟨w, hw, rfl⟩ := mem_ends_symm.1 hy
      rw [ends_h_symm _ hw.le] at h8
      exact h7 w (mem_ball_zero_iff.2 (h8.trans_le (min_le_left _ _))) e }
  -- the thin sets
  obtain ⟨K, hK, hKn, hKs⟩ := exists_thinCompact (Φ := Φ) (Φb := Φb) hσ
  have h8 : ∀ e : Ends X.B, ∃ η > 0, ∀ y ∈ X.𝓕.𝔅.ends.D e, y ∈ K → η ≤ ‖X.𝓕.𝔅.ends.h e y‖ := fun e => by
    have a3 := X.𝓕.𝔅.isHolChart e.2
    have a4 : (X.𝓕.𝔅.chart e.1).symm 0 = e.1 := chart_symm_zero_of e.2
    have a5 : ContinuousAt (X.𝓕.𝔅.chart e.1).symm 0 := (X.𝓕.𝔅.chart e.1).continuousAt_symm (a3.2 (mem_closedBall_zero_iff.2 (by rw [norm_zero]; exact zero_le_one)))
    have a6 := a5.eventually (hK.isClosed.isOpen_compl.mem_nhds (by rw [a4]; exact fun h => hKn _ h e.2))
    obtain ⟨η, hη, a7⟩ := Metric.eventually_nhds_iff_ball.1 a6
    refine ⟨η, hη, fun y hy hyK => not_lt.1 fun a8 => ?_⟩
    obtain ⟨w, hw, rfl⟩ := mem_ends_symm.1 hy
    rw [ends_h_symm _ hw.le] at a8
    exact a7 w (mem_ball_zero_iff.2 a8) hyK
  choose η hη h9 using h8
  have h10 : ∀ e : Ends X.B, ∀ᶠ x : X.Sp 0 in 𝓝 X.center, e.1 ∈ (NodedSurface.sigma X.Y).nodalPts → ‖(gluePar x.1).at' e.1‖ < min (min r₂ 1 ^ 2) (min r₂ 1 * η e) := fun e => by
    by_cases he : e.1 ∈ (NodedSurface.sigma X.Y).nodalPts
    · exact (eventually_at_lt he (lt_min (pow_pos hε 2) (mul_pos hε (hη e)))).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => absurd h he
  filter_upwards [eventually_all.2 h10, hX] with x h11 h12 hx
  refine ⟨hsep, fun e he => (h11 e he.1).trans_le (min_le_left _ _), fun i hi e y hy => ?_, h12 hx⟩
  have key : ∀ e' ∈ (endPairs X.B (gluePar x.1) univ).A, y ∈ X.𝓕.𝔅.ends.D e' → ‖(gluePar x.1).at' e'.1‖ < min r₂ 1 * ‖X.𝓕.𝔅.ends.h e' y‖ := fun e' he' hy' =>
    ((h11 e' he'.1).trans_le (min_le_right _ _)).trans_le (mul_le_mul_of_nonneg_left (h9 e' y hy' (hKs i hi e hy)) hε.le)
  exact ⟨⟨mem_univ y, fun e' he' _ hy' => (key e' he' hy').trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))⟩, fun e' he' _ hy' => key e' he' hy'⟩

end SFT
