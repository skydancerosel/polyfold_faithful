import SFT.Orientation.ChartCurveFactor
import SFT.Orientation.CurveRelation
import SFT.Orientation.ChartLetters
import SFT.Orientation.CentreDeco
import SFT.Orientation.NeckWords
import SFT.Orientation.JoinDeco

/-!
# The words, the cylinders and the exponents of the two floors of a joined building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `f` be an isomorphism of the building which is joined from `v` and `u` with the centre of a chart `X`, and `φ` the map of the letters of the words to the punctures of `X`.

* `Building.isOrbitCyl_join`, `Building.isOrbitCyl_of_iso`: the trivial cylinders of a joined building are orbit cylinders.
* `OrbitData.Marked.part`: coordinates which are adapted to rays are adapted on every part of the surface.
* `ChartData.IsCurveWord`, `Building.IsLetters.isCurveWord`: the words `uppSplit` and `lowSplit` belong to the order of the ends in the decorations of `u` and `v`.
* `Building.IsLetters.exists_floor_lists`: the words of the punctures of the floors as lists.
* **`Building.IsLetters.exists_block_factors`**: two operators which are, up to compact operators, the operators at the objects over the floors plus isomorphisms, with the exponents of the words of `f` and `φ`, give the coordinates, the two equations for the orientations and the equation `(-1)^(m + (k_u + k_v)) = faceSign` together.
* `Building.freePos_of_isEmpty`, `Building.freeNeg_of_isEmpty`: the words if no end is matched.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks CylEnd NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition ChartData SFT.Orientation Filler SecCoord RetractBundle Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The trivial cylinders of a joined building -/

namespace Building

variable {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u}

/-- The trivial cylinders of a joined building are orbit cylinders, if the two floors have none. -/
theorem isOrbitCyl_join (nv : ∀ y, ¬ v.data.IsTrivialCyl y) (nu : ∀ y, ¬ u.data.IsTrivialCyl y) {q p : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.S} (hc : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsCylPair q p) :
    (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsOrbitCyl p q := by
  have hB := (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).isBuilding
  have key : ∀ {κ : CylEnd.Sp.S → (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).dom.S} {j : ℕ} {P : orbits H}, BuildingData.Agree κ (cylD P) (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data j → (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsCylPair (κ pI) (κ p0) →
      (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsOrbitCyl (κ p0) (κ pI) → q ∈ range κ → (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsOrbitCyl p q := by
    rintro κ j P hA h1 h2 ⟨y, rfl⟩
    have := connected_Sp
    have e : connectedComponent (κ y) = connectedComponent (κ pI) := connectedComponent_eq (hA.emb.continuous.image_connectedComponent_subset y (mem_image_of_mem _ (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)))
    have h3 : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).data.IsCylPair (κ y) (κ p0) := ⟨hc.1, h1.2.1, e ▸ h1.2.2.1, hc.2.2.2⟩
    rw [hc.unique_right hB h3, h3.unique_left hB h1]
    exact h2
  rcases join_pt_cases hv hu M q with ⟨y, rfl⟩ | ⟨y, rfl⟩ | ⟨s, y, rfl⟩ | ⟨s, y, rfl⟩
  · exact (nv y (((agree_joinLow hv hu M).isTrivialCyl_iff (Building.isBuilding _).floor_node y).2 hc.2.2.2)).elim
  · exact (nu y (((agree_joinUpp hv hu M).isTrivialCyl_iff (Building.isBuilding _).floor_node y).2 hc.2.2.2)).elim
  · exact key (agree_lowCylPt hv hu M s) (isCylPair_lowCylPt hv hu M s) (isOrbitCyl_lowCylPt hv hu M s) ⟨y, rfl⟩
  · exact key (agree_uppCylPt hv hu M s) (isCylPair_uppCylPt hv hu M s) (isOrbitCyl_uppCylPt hv hu M s) ⟨y, rfl⟩

/-- An isomorphism with the centre of a chart keeps orbit cylinders. -/
theorem isOrbitCyl_of_iso {X : ChartData δ} {β : Building H 3 (δ.δ 0).δ} (g : Iso (bld X.hB) β) {q p : X.Srf.S} (hc : X.B.IsCylPair q p) (h : β.data.IsOrbitCyl (g.φ.φ p) (g.φ.φ q)) : X.B.IsOrbitCyl p q := by
  obtain ⟨φ, φ', h1, P, hP, γ, hγ, c, h2⟩ := h
  obtain ⟨r, hr⟩ := g.comm_a
  have hs := h1.pull g.φ
  have h0 : ∀ w : ℝ × ℝ, X.Srf.polar (g.φ.chart φ) w ∉ X.B.punct ∧ X.Srf.polar (g.φ.chart φ) w ∈ connectedComponent p := fun w => by
    have h3 : X.Srf.polar (g.φ.chart φ) w ∈ connectedComponent p \ {q} := hs.source ▸ (g.φ.chart φ).map_target (hs.target ▸ mem_univ _)
    refine ⟨fun h4 => ?_, h3.1⟩
    rcases pts_of_cylPair X.hB hc (Or.inl h4) (connectedComponent_eq hc.2.2.1 ▸ h3.1) with h5 | h5
    · exact h3.2 h5
    · have h6 : g.φ.chart φ (X.Srf.polar (g.φ.chart φ) w) = expPolar w := (g.φ.chart φ).right_inv (hs.target ▸ mem_univ _)
      rw [h5, hs.pos.2.1] at h6
      exact expPolar_ne_zero w h6.symm
  refine ⟨_, _, hs, P, (g.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt p).symm.trans hP, γ, hγ, c - r (X.B.floor p), fun w => ?_⟩
  have h3 := h2 w
  rw [← g.φ.φ_polar φ w, hr _ (h0 w).1, g.comm_u _ (h0 w).1] at h3
  have h4 : X.B.floor (X.Srf.polar (g.φ.chart φ) w) = X.B.floor p := X.hB.floor_component (h0 w).2
  refine ⟨?_, h3.2⟩
  have h5 := h3.1
  change X.B.a _ + r (X.B.floor _) = _ at h5
  rw [h4] at h5
  linarith

end Building

/-! ## 2. Coordinates and words on a part -/

/-- The coordinates of a part are adapted to the rays. -/
theorem OrbitData.Marked.part {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} {𝒪 : OrbitData W J a u} {ray : X.S → E2} (h : 𝒪.Marked ray) {I : Type} [Fintype I] (𝒰 : W.Partition I) (i : I) : (𝒰.orbits 𝒪 i).Marked fun y => ray (𝒰.val i y) := fun x => by
  obtain ⟨r, hr, e⟩ := h ⟨𝒰.val i x.1, x.2⟩
  exact ⟨r, hr, (congrArg (fun L : E2 →L[ℝ] ℂ => L (ray (𝒰.val i x.1))) (d_part (hU := 𝒰.closed i) (h := 𝒪.φ ⟨𝒰.val i x.1, x.2⟩) ((𝒪.end_ ⟨𝒰.val i x.1, x.2⟩).end_.hol.2.2 _ (𝒪.end_ ⟨𝒰.val i x.1, x.2⟩).end_.hol.1).1)).trans e⟩

section Word

variable {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : Building.PMatching v u} {d : Building.Deco bp v} {d' : Building.Deco bp u}

/-- **The word `w` for the curves `w₀` of the part `i`**: `w` is the word of the part with the trivial cylinders split off, for every order `lA` of the punctures of the curves which is the order of the ends in `d₀`. `φ₀` takes the points of `w₀` to the building. -/
def ChartData.IsCurveWord (X : ChartData δ) (i : Bool) {w₀ : Building H 3 (δ.δ 0).δ} (φ₀ : w₀.dom.S → X.Srf.S) (d₀ : Building.Deco bp w₀) (w : List X.Srf.S) : Prop :=
  ∀ {A : Type} {val : A → X.Srf.S} {lA : List A}, lA.map val = d₀.ends.map φ₀ → X.IsSplitWord (fun x => x) i val lA w

/-- The words of the two floors of a joined building. -/
theorem Building.IsLetters.isCurveWord {X : ChartData δ} {f : Building.Iso (Building.join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (bld X.hB)} {φ : SFT.Weyl.CylLetter (v.dom.S ⊕ u.dom.S) → X.Srf.S} (h : Building.IsLetters f d d' φ) (nv : ∀ y, ¬ v.data.IsTrivialCyl y) (nu : ∀ y, ¬ u.data.IsTrivialCyl y) :
    X.IsCurveWord true (fun y => f.φ.φ (Building.joinUpp hv hu M y)) d' ((Building.uppSplit M d d').map φ) ∧ X.IsCurveWord false (fun y => f.φ.φ (Building.joinLow hv hu M y)) d ((Building.lowSplit M d d').map φ) :=
  ⟨fun hA => isSplitWord_upp_of_iso (X := X) (Building.Iso.refl (bld X.hB)) h nu hA, fun hA => isSplitWord_low_of_iso (X := X) (Building.Iso.refl (bld X.hB)) h nv hA⟩

end Word

/-! ## 3. The two floors and the sign -/

section Two

open SFT.Weyl

variable [CompactSpace Q] {bp : orbits H → Q} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : Building.PMatching v u} {d : Building.Deco bp v} {d' : Building.Deco bp u} {X : ChartData δ}
  {f : Building.Iso (Building.join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (bld X.hB)} {φ : CylLetter (v.dom.S ⊕ u.dom.S) → X.Srf.S}

/-- The point of a puncture of a part determines the puncture. -/
theorem ChartData.injective_ptPart (X : ChartData δ) (i : Bool) : Injective fun y : (X.floorPart.sys i).Γ => X.floorPart.val i y.1 := fun _ _ h => Subtype.ext (pval_injective h)

/-- **The words of the punctures of the two floors as lists `l i`.** The matching may be empty, and the floors may have free punctures of one sign only. -/
theorem Building.IsLetters.exists_floor_lists (h : Building.IsLetters f d d' φ) :
    ∃ l : ∀ i, List (X.floorPart.sys i).Γ, (∀ i, (l i).Nodup) ∧ (∀ i x, x ∈ l i) ∧ (l true).map (fun y => X.floorPart.val true y.1) = (Building.uppWord M d d').map φ ∧ (l false).map (fun y => X.floorPart.val false y.1) = (Building.lowWord M d d').map φ := by
  have hr : ∀ i (t : ℕ), (∀ x, x ∈ X.floorPart.U i ↔ X.B.floor x = t) → ∀ p, p ∈ range (fun y : (X.floorPart.sys i).Γ => X.floorPart.val i y.1) ↔ p ∈ X.B.punct ∧ X.B.floor p = t := fun i t ht p => by
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.2, (ht _).1 (pval_mem y.1)⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨z, rfl⟩ := exists_pval (hU := X.floorPart.closed i) ((ht p).2 h2)
      exact ⟨⟨z, h1⟩, rfl⟩
  obtain ⟨l₂, a1, a2, a3⟩ := h.exists_list_upp (X.injective_ptPart true) (hr true 1 fun x => (mem_floorPart_iff f.top x).1)
  obtain ⟨l₁, b1, b2, b3⟩ := h.exists_list_low (X.injective_ptPart false) (hr false 0 fun x => (mem_floorPart_iff f.top x).2)
  exact ⟨fun i => i.rec l₁ l₂, fun i => by cases i; exacts [b2, a2], fun i => by cases i; exacts [b3, a3], a1, b1⟩

/-- **The exponents of the floors and of the necks.** `m` is any number with the property which the reading at the necks gives, for the same `f` and `φ`. -/
theorem Building.IsLetters.neg_one_pow_floors (hB : ∀ m, (bld X.hB).IsLevel δ m) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u) {l₂ l₂' : List (X.floorPart.sys true).Γ} {l₁ l₁' : List (X.floorPart.sys false).Γ}
    (h₂ : l₂.map (fun y => X.floorPart.val true y.1) = (Building.uppWord M d d').map φ) (h₂' : l₂'.map (fun y => X.floorPart.val true y.1) = (Building.uppSplit M d d').map φ) (h₁ : l₁.map (fun y => X.floorPart.val false y.1) = (Building.lowWord M d d').map φ) (h₁' : l₁'.map (fun y => X.floorPart.val false y.1) = (Building.lowSplit M d d').map φ)
    {ku kv : ℕ} (hku : (ku : ZMod 2) = koszulExp (ptPr (X.floorPart.orbits 𝒪 true) 𝔉) l₂ l₂') (hkv : (kv : ZMod 2) = koszulExp (ptPr (X.floorPart.orbits 𝒪 false) 𝔉) l₁ l₁') {m : ℕ}
    (hm : ∀ {Γ₂ Γ₁ : Type} {pt₂ : Γ₂ → (bld X.hB).dom.S} {pt₁ : Γ₁ → (bld X.hB).dom.S} (_ : Injective pt₂) (_ : Injective pt₁) {ϖ₂ : Γ₂ → ZMod 2} {ϖ₁ : Γ₁ → ZMod 2} (_ : ∀ y, ϖ₂ y = Building.ptPar 𝔉.orbPar (bld X.hB) (pt₂ y)) (_ : ∀ y, ϖ₁ y = Building.ptPar 𝔉.orbPar (bld X.hB) (pt₁ y))
        {l₂ l₂' : List Γ₂} {l₁ l₁' : List Γ₁} (_ : l₂.map pt₂ = (Building.uppWord M d d').map φ) (_ : l₂'.map pt₂ = (Building.uppSplit M d d').map φ) (_ : l₁.map pt₁ = (Building.lowWord M d d').map φ) (_ : l₁'.map pt₁ = (Building.lowSplit M d d').map φ)
        {ku kv : ℕ} (_ : (ku : ZMod 2) = koszulExp ϖ₂ l₂ l₂') (_ : (kv : ZMod 2) = koszulExp ϖ₁ l₁ l₁'), (-1 : ℚ) ^ (m + (ku + kv)) = Building.faceSign M d d' 𝔉.orbPar) :
    (-1 : ℚ) ^ (m + (ku + kv)) = Building.faceSign M d d' 𝔉.orbPar := by
  have hp : ∀ i (y : (X.floorPart.sys i).Γ), ptPr (X.floorPart.orbits 𝒪 i) 𝔉 y = Building.ptPar 𝔉.orbPar (bld X.hB) (X.floorPart.val i y.1) := fun i y => by
    change 𝔉.orbPar (𝒪.at_ ⟨X.floorPart.val i y.1, y.2⟩) = SFT.opar 𝔉.orbPar (X.B.orbit (X.floorPart.val i y.1))
    rw [orbit_at hB 𝔉 𝒪 ⟨X.floorPart.val i y.1, y.2⟩]
    rfl
  exact hm (X.injective_ptPart true) (X.injective_ptPart false) (hp true) (hp false) h₂ h₂' h₁ h₁' hku hkv

/-- **The inputs of the sign rule from the two floors, in one statement.** `S₂`, `S₁` are the operators of the upper and of the lower floor, with the orientations `o₂`, `o₁` for the orders `l₂`, `l₁` of the punctures; `T₂`, `T₁` are the operators at the objects over the floors. The words, the exponents `k_u`, `k_v` and the number `m` of the necks belong to the same isomorphism `f` and the same map `φ`. The relations of the coordinates with the curves are kept for the same `A_u`, `G_u`, `A_v`, `G_v`. -/
theorem Building.IsLetters.exists_block_factors (hB : ∀ m, (bld X.hB).IsLevel δ m) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u) {l₂ l₂' : List (X.floorPart.sys true).Γ} {l₁ l₁' : List (X.floorPart.sys false).Γ}
    (h₂ : l₂.map (fun y => X.floorPart.val true y.1) = (Building.uppWord M d d').map φ) (h₂' : l₂'.map (fun y => X.floorPart.val true y.1) = (Building.uppSplit M d d').map φ) (h₁ : l₁.map (fun y => X.floorPart.val false y.1) = (Building.lowWord M d d').map φ) (h₁' : l₁'.map (fun y => X.floorPart.val false y.1) = (Building.lowSplit M d d').map φ)
    {E₂ F₂ E₁ F₁ X₂ W₂ X₁ W₁ : Type} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂] [CompleteSpace W₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [CompleteSpace W₁]
    {S₂ : FredholmOp E₂ F₂} {S₁ : FredholmOp E₁ F₁} {T₂ : FredholmOp X₂ W₂} {T₁ : FredholmOp X₁ W₁} {o₂ : Orientation.Or S₂} {o₁ : Orientation.Or S₁} {ou : Orientation.Or T₂} {ov : Orientation.Or T₁}
    {R₂ : E₂ → X₂ → Prop} {RF₂ : F₂ → W₂ → Prop} {R₁ : E₁ → X₁ → Prop} {RF₁ : F₁ → W₁ → Prop} {hol₂ hol₁ : Prop}
    (H₂ : Orientation.HasFactor S₂ T₂ o₂ ou (koszulExp (ptPr (X.floorPart.orbits 𝒪 true) 𝔉) l₂ l₂') R₂ RF₂ hol₂) (H₁ : Orientation.HasFactor S₁ T₁ o₁ ov (koszulExp (ptPr (X.floorPart.orbits 𝒪 false) 𝔉) l₁ l₁') R₁ RF₁ hol₁) :
    ∃ (C D C' D' : Type) (_ : NormedAddCommGroup C) (_ : NormedSpace ℝ C) (_ : CompleteSpace C) (_ : NormedAddCommGroup D) (_ : NormedSpace ℝ D) (_ : CompleteSpace D) (_ : NormedAddCommGroup C') (_ : NormedSpace ℝ C') (_ : CompleteSpace C') (_ : NormedAddCommGroup D') (_ : NormedSpace ℝ D') (_ : CompleteSpace D')
      (Cu : FredholmOp C D) (Cv : FredholmOp C' D') (Au : E₂ ≃L[ℝ] (X₂ × C)) (Gu : F₂ ≃L[ℝ] (W₂ × D)) (Av : E₁ ≃L[ℝ] (X₁ × C')) (Gv : F₁ ≃L[ℝ] (W₁ × D'))
      (nu : Orientation.Near Au Gu S₂ (Orientation.prodOp T₂ Cu)) (nv : Orientation.Near Av Gv S₁ (Orientation.prodOp T₁ Cv)) (iu : Orientation.IsIso Cu) (iv : Orientation.IsIso Cv) (ku kv : ℕ),
      Orientation.glue nu o₂ = Orientation.sgn ku (Orientation.sumRay ou (Orientation.unitOr iu)) ∧ Orientation.glue nv o₁ = Orientation.sgn kv (Orientation.sumRay ov (Orientation.unitOr iv)) ∧
      (∀ x, R₂ x (Au x).1) ∧ (∀ g, RF₂ g (Gu g).1) ∧ (hol₂ → ∀ x, (Gu (S₂.1 x)).2 = Cu.1 (Au x).2) ∧ (∀ x, R₁ x (Av x).1) ∧ (∀ g, RF₁ g (Gv g).1) ∧ (hol₁ → ∀ x, (Gv (S₁.1 x)).2 = Cv.1 (Av x).2) ∧
      ∀ m : ℕ, (∀ {Γ₂ Γ₁ : Type} {pt₂ : Γ₂ → (bld X.hB).dom.S} {pt₁ : Γ₁ → (bld X.hB).dom.S} (_ : Injective pt₂) (_ : Injective pt₁) {ϖ₂ : Γ₂ → ZMod 2} {ϖ₁ : Γ₁ → ZMod 2} (_ : ∀ y, ϖ₂ y = Building.ptPar 𝔉.orbPar (bld X.hB) (pt₂ y)) (_ : ∀ y, ϖ₁ y = Building.ptPar 𝔉.orbPar (bld X.hB) (pt₁ y))
          {l₂ l₂' : List Γ₂} {l₁ l₁' : List Γ₁} (_ : l₂.map pt₂ = (Building.uppWord M d d').map φ) (_ : l₂'.map pt₂ = (Building.uppSplit M d d').map φ) (_ : l₁.map pt₁ = (Building.lowWord M d d').map φ) (_ : l₁'.map pt₁ = (Building.lowSplit M d d').map φ)
          {ku kv : ℕ} (_ : (ku : ZMod 2) = koszulExp ϖ₂ l₂ l₂') (_ : (kv : ZMod 2) = koszulExp ϖ₁ l₁ l₁'), (-1 : ℚ) ^ (m + (ku + kv)) = Building.faceSign M d d' 𝔉.orbPar) →
        (-1 : ℚ) ^ (m + (ku + kv)) = Building.faceSign M d d' 𝔉.orbPar := by
  obtain ⟨Cu, Au, Gu, nu, iu, ku, hku, a1, a2, a3, a4⟩ := H₂
  obtain ⟨Cv, Av, Gv, nv, iv, kv, hkv, b1, b2, b3, b4⟩ := H₁
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, Cu, Cv, Au, Gu, Av, Gv, nu, nv, iu, iv, ku, kv, a4, b4, a1, a2, a3, b1, b2, b3, fun m hm => Building.IsLetters.neg_one_pow_floors hB 𝔉 𝒪 h₂ h₂' h₁ h₁' hku hkv hm⟩

/-- If no end is matched, then every positive end of the lower floor is free, so it has a trivial cylinder in the upper floor. -/
theorem Building.freePos_of_isEmpty [IsEmpty M.dom] : Building.freePos M d = d.P :=
  List.filter_eq_self.2 fun _ _ => by simp

/-- If no end is matched, then every negative end of the upper floor is free, so it has a trivial cylinder in the lower floor. -/
theorem Building.freeNeg_of_isEmpty [IsEmpty M.dom] : Building.freeNeg M d' = d'.N :=
  List.filter_eq_self.2 fun _ _ => by simp

end Two

end SFT
