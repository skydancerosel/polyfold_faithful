import SFT.Building.IndexOrbitCompare
import SFT.Building.IndexOrbitFormula

/-!
# The index formula for all components

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; the formula is Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, Proposition 1.7.1.

The surface may have components without punctures. On every such component one regular point is made a puncture (`index_addP`), and there the frame of the bundle which extends smoothly over the point is used. So on a closed
component the first Chern number is the degree of a frame over the complement of one point, relative to a frame over the point.

* `exists_regular_points`: the additional points.
* **`index_of_addP`**: the formula for a bundle with values in complex vector spaces of dimension `k`.
* `OrbitData.c1`: the first Chern number for a map with ends at periodic orbits; `c1_eq_chernP`: it does not depend on the points; `c1_eq_chern`: comparison if every component has a puncture.
* **`OrbitData.index_orbits_all`**, **`index_full_all`**, **`index_domain_all`**, **`index_formula_all`**: the index formulas without a condition on the punctures. For `Γ = ∅` the last one is
  `(n - 3)(2 - 2 g) + 2 c₁ + 2 r`.
* **`Building.index_linearized_all`**: the linearized operator of a building.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.EndSystem.EndBundle
open SFT.Fredholm (Ambient SumV sumCS SmLoop)

noncomputable section

namespace SFT

/-! ## 1. The additional points -/

/-- **Finitely many regular points** which meet all components without punctures, and only these. -/
theorem exists_regular_points {X : NodedSurface} (W : EndSystem X) : ∃ Z : Set X.S, Z.Finite ∧ Disjoint Z W.pts ∧ (∀ z : X.S, ∃ x ∈ W.Γ ∪ Z, z ∈ connectedComponent x) ∧
    ∀ z ∈ Z, ∀ x ∈ W.Γ, z ∉ connectedComponent x := by
  classical
  rcases isEmpty_or_nonempty X.S with h0 | h0
  · exact ⟨∅, finite_empty, empty_disjoint _, fun z => (h0.false z).elim, fun z => (h0.false z).elim⟩
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  have : Finite (ConnectedComponents X.S) := finite_components X.conn
  have h1 : ∀ c : ConnectedComponents X.S, ∃ z ∉ W.pts, ConnectedComponents.mk z = c := fun c => by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
    obtain ⟨s, hs⟩ := hφ.exists_polar_mem (inter_mem (nhdsWithin_le_nhds (isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := y)))) (EndSystem.eventually_ne_notMem (W := W) y))
    obtain ⟨-, h2, h3⟩ := hs (s, 0) le_rfl
    exact ⟨_, h3, ConnectedComponents.coe_eq_coe'.2 h2⟩
  choose f h2 h3 using h1
  refine ⟨f '' {c | ∀ x ∈ W.Γ, ConnectedComponents.mk x ≠ c}, (Set.toFinite _).image f, disjoint_left.2 ?_, fun z => ?_, ?_⟩
  · rintro _ ⟨c, -, rfl⟩; exact h2 c
  · by_cases h : ∃ x ∈ W.Γ, ConnectedComponents.mk x = ConnectedComponents.mk z
    · obtain ⟨x, hx, e⟩ := h
      exact ⟨x, Or.inl hx, ConnectedComponents.coe_eq_coe'.1 e.symm⟩
    · push Not at h
      exact ⟨_, Or.inr ⟨_, h, rfl⟩, ConnectedComponents.coe_eq_coe'.1 (h3 _).symm⟩
  · rintro _ ⟨c, hc, rfl⟩ x hx h
    exact hc x hx ((ConnectedComponents.coe_eq_coe'.2 h).symm.trans (h3 c))

/-! ## 2. The formula for a bundle -/

section Bundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀]
  {Z : Set X.S} (hZ : Z.Finite) (hd : Disjoint Z W.pts) {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {ℓ : ℕ} {hℓ : 2 ≤ ℓ}

lemma disjoint_punct (hd : Disjoint Z W.pts) : Disjoint W.Γ Z := disjoint_left.2 fun _ hx hz => disjoint_left.1 hd hz (Or.inl hx)

lemma memL {x : X.S} (hx : x ∈ W.Γ) : x ∈ (W.addP hZ hd).Γ := Or.inl hx

lemma memR {x : X.S} (hx : x ∈ Z) : x ∈ (W.addP hZ hd).Γ := Or.inr hx

/-- A sum over the punctures of `W⁺`. -/
lemma sum_addP [Fintype W.Γ] [Fintype Z] [Fintype (W.addP hZ hd).Γ] (f : (W.addP hZ hd).Γ → ℤ) : ∑ x, f x = ∑ x : W.Γ, f ⟨x.1, memL hZ hd x.2⟩ + ∑ z : Z, f ⟨z.1, memR hZ hd z.2⟩ := by
  classical
  let e : W.Γ ⊕ Z → (W.addP hZ hd).Γ := fun x => x.elim (fun x => ⟨x.1, memL hZ hd x.2⟩) fun z => ⟨z.1, memR hZ hd z.2⟩
  have he : Bijective e := by
    refine ⟨?_, ?_⟩
    · rintro (⟨x, hx⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩) hxy
      · have h1 : x = y := congrArg Subtype.val hxy
        subst h1; rfl
      · have h1 : x = y := congrArg Subtype.val hxy
        subst h1; exact (disjoint_left.1 (disjoint_punct hd) hx hy).elim
      · have h1 : x = y := congrArg Subtype.val hxy
        subst h1; exact (disjoint_left.1 (disjoint_punct hd) hy hx).elim
      · have h1 : x = y := congrArg Subtype.val hxy
        subst h1; rfl
    · rintro ⟨x, hx | hx⟩
      exacts [⟨Sum.inl ⟨x, hx⟩, rfl⟩, ⟨Sum.inr ⟨x, hx⟩, rfl⟩]
  exact (he.sum_comp f).symm.trans (Fintype.sum_sum_type _)

/-- **The index formula for a bundle, with components without punctures.** `𝓕` are frames at the punctures and at the additional points `Z`, with the loop `0` at the points of `Z`; `𝒢` is a frame over the complement of all
these points. -/
theorem index_of_addP [Nonempty X.S] [Fintype W.Γ] [Fintype (W.addP hZ hd).Γ] {hM : B.IsMatched} (hV : Global.Values F₀ B) (hE : B.IsAsymptotic A) (hA : B.IsZeroOrder A) (𝓕 : (B.addP hZ hd).PunctureFrames A)
    (h0 : ∀ z : Z, (𝓕.Φ ⟨z.1, memR hZ hd z.2⟩).loop = Mdl.zeroLoop _) (𝒢 : GlobalFrame F₀ 𝓕) {D : ScOperator (sec hM (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)}
    (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hM (hℓ.trans (Nat.le_succ ℓ)) m z v) y) (m : ℕ) {ε : ℝ} (hε : 0 < ε) (hε' : ∀ x ∈ (W.addP hZ hd).Γ, ε < W.w (m + 1) x) :
    (D m).IsFredholm ∧ fredholmIndex (D m) = 2 * finrank ℂ F₀ * (1 + X.conn.nodes.ncard - X.conn.arithGenus - W.D.ncard) - finrank ℂ F₀ * W.Γ.ncard +
      ∑ x : W.Γ, czE (𝓕.Φ ⟨x.1, memL hZ hd x.2⟩).J₀ (𝓕.Φ ⟨x.1, memL hZ hd x.2⟩).loop ε + 2 * 𝒢.chern := by
  classical
  have : Fintype Z := hZ.fintype
  obtain ⟨D', hD'⟩ := exists_crOp (isMatched_addP hZ hd hM) (isZeroOrder_addP hZ hd hA) hℓ
  have h1 := index_addP hZ hd hV hE hA hD hD' m m
  have h2 := (𝒢.index_formula (isMatched_addP hZ hd hM) (isZeroOrder_addP hZ hd hA) m hD' hε hε').2
  refine ⟨h1.1, h1.2.trans ?_⟩
  have h3 : ∀ z : Z, czE (𝓕.Φ ⟨z.1, memR hZ hd z.2⟩).J₀ (𝓕.Φ ⟨z.1, memR hZ hd z.2⟩).loop ε = -(finrank ℂ F₀ : ℤ) := fun z => by
    have h4 : ε < 2 * Real.pi := (hε' z.1 (Or.inr z.2)).trans (W.lt _ _)
    rw [h0, czE_zero _ hε h4]
    have h5 := (𝓕.Φ ⟨z.1, memR hZ hd z.2⟩).J₀.finrank_eq
    have h6 := (𝒢.e ⟨z.1, memR hZ hd z.2⟩).toLinearEquiv.finrank_eq
    have h7 : finrank ℝ F₀ = 2 * finrank ℂ F₀ := finrank_real_of_complex F₀
    congr 2; omega
  have h4 : ((W.addP hZ hd).Γ.ncard : ℤ) = W.Γ.ncard + Z.ncard := by
    rw [show (W.addP hZ hd).Γ = W.Γ ∪ Z from rfl, ncard_union_eq (disjoint_punct hd) W.finite hZ]; push_cast; rfl
  have h5 : (W.addP hZ hd).D = W.D := rfl
  rw [h2, sum_addP hZ hd, Finset.sum_congr rfl fun z _ => h3 z, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, h4, h5]
  simp only [nsmul_eq_mul]
  ring

end Bundle

/-! ## 3. Maps with ends at periodic orbits -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q}

namespace OrbitData

variable (𝒪 : OrbitData W J a u) (h : W.IsSmoothCylMap J.Jtilde a u) {Z : Set X.S} (hZ : Z.Finite) (hd : Disjoint Z W.pts)

include 𝒪 in
lemma cdim_sum : (sumCS (stdCS (n - 1))).cdim = finrank ℂ (CxE n) := by
  have h1 := (sumCS (stdCS (n - 1))).finrank_eq
  have h2 : finrank ℝ (SumV (GWMemoir.StdE (n - 1))) = 2 + 2 * (n - 1) :=
    ((WithLp.linearEquiv 2 ℝ (ℂ × GWMemoir.StdE (n - 1))).finrank_eq).trans (by rw [finrank_prod, Complex.finrank_real_complex, GWMemoir.finrank_stdE])
  have h3 := H.one_le
  rw [finrank_euclideanSpace_fin]; omega

theorem exists_frameP (x : (W.addP hZ hd).Γ) : ∃ Θ : ((mapBundle 𝒜 h).addP hZ hd).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u), Θ.x = x.1 ∧ Θ.x ∈ Θ.U ∧ Θ.J₀ = sumCS (stdCS (n - 1)) ∧
    (∀ hx : x.1 ∈ W.Γ, Θ.loop = 𝒪.loop ⟨x.1, hx⟩) ∧ (x.1 ∈ Z → Θ.loop = Mdl.zeroLoop _) := by
  have hA := isZeroOrder_mapTerm 𝒜 h
  by_cases hx : x.1 ∈ W.Γ
  · obtain ⟨Ψ, h1, h2⟩ := 𝒪.exists_asymForm 𝒜 h ⟨x.1, hx⟩
    obtain ⟨Θ, h3, h4, h5, h6⟩ := (Ψ.addP hZ hd).exists_frame (isZeroOrder_addP hZ hd hA) (Or.inl x.2)
    exact ⟨Θ, h3, h4, h5.trans h1, fun _ => Subtype.ext (h6.trans h2), fun hz => absurd hz (disjoint_left.1 (disjoint_punct hd) hx)⟩
  · have hz : x.1 ∈ Z := x.2.resolve_left hx
    obtain ⟨Ψ, h1, h2⟩ := exists_asymForm_add (F₀ := CxE n) hZ hd (notMem_pts hd hz) hA (isCxMap_aK 𝒜 _) (sumCS (stdCS (n - 1))) (cdim_sum 𝒪)
    obtain ⟨Θ, h3, h4, h5, h6⟩ := Ψ.exists_frame (isZeroOrder_addP hZ hd hA) (Or.inl x.2)
    exact ⟨Θ, h3, h4, h5.trans h1, fun hx' => absurd hx' hx, fun _ => Subtype.ext (h6.trans h2)⟩

/-- **The frames `ℂ ⊕ ψ_x` at the punctures, and smooth frames at the additional points.** -/
def framesP : ((mapBundle 𝒜 h).addP hZ hd).PunctureFrames (mapTerm 𝒜 a u) where
  V _ := SumV (GWMemoir.StdE (n - 1))
  Φ x := (𝒪.exists_frameP 𝒜 h hZ hd x).choose
  at_x x := (𝒪.exists_frameP 𝒜 h hZ hd x).choose_spec.1
  mem x := (𝒪.exists_frameP 𝒜 h hZ hd x).choose_spec.2.1

/-- The first Chern number relative to the trivializations `ψ_x`, computed with the additional points `Z`. -/
def chernP [Fintype (W.addP hZ hd).Γ] (hc : ∀ z : X.S, ∃ x ∈ (W.addP hZ hd).Γ, z ∈ connectedComponent x) : ℤ :=
  ((values_addP hZ hd (values_mapBundle 𝒜 h)).exists_globalFrame (𝒪.framesP 𝒜 h hZ hd) hc).some.chern

theorem index_orbitsP [Nonempty X.S] [Fintype W.Γ] [Fintype (W.addP hZ hd).Γ] (hc : ∀ z : X.S, ∃ x ∈ (W.addP hZ hd).Γ, z ∈ connectedComponent x) {ℓ : ℕ} {hℓ : 2 ≤ ℓ} (m : ℕ)
    {D : ScOperator (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) ((mapBundle 𝒜 h).sp ℓ hℓ)}
    (hD : ∀ m v y, (mapBundle 𝒜 h).ev hℓ m y (D m v) = (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) (fun z => sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m z v) y) :
    (D m).IsFredholm ∧ fredholmIndex (D m) =
      2 * n * (1 + X.conn.nodes.ncard - X.conn.arithGenus - W.D.ncard) - (n + 1) * W.Γ.ncard + ∑ x, 𝒪.sgn x * 𝒪.mu x + 2 * 𝒪.chernP 𝒜 h hZ hd hc := by
  obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x : (W.addP hZ hd).Γ, ε < W.w (m + 1) x.1 := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x : (W.addP hZ hd).Γ, ε < W.w (m + 1) x.1 := Filter.eventually_all.2 fun x => nhdsWithin_le_nhds (gt_mem_nhds (W.w_pos (m + 1) x.1))
    obtain ⟨ε, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨ε, h3, h2⟩
  have hs := fun x => (𝒪.exists_frameP 𝒜 h hZ hd x).choose_spec.2.2
  obtain ⟨h1, h2⟩ := index_of_addP hZ hd (values_mapBundle 𝒜 h) (isAsymptotic_mapBundle 𝒜 h 𝒪.hasOrbitEnds) (isZeroOrder_mapTerm 𝒜 h) (𝒪.framesP 𝒜 h hZ hd) (fun z => (hs ⟨z.1, memR hZ hd z.2⟩).2.2 z.2)
    ((values_addP hZ hd (values_mapBundle 𝒜 h)).exists_globalFrame (𝒪.framesP 𝒜 h hZ hd) hc).some hD m hε fun x hx => hε' ⟨x, hx⟩
  refine ⟨h1, h2.trans ?_⟩
  have h3 : ∀ x : W.Γ, czE ((𝒪.framesP 𝒜 h hZ hd).Φ ⟨x.1, memL hZ hd x.2⟩).J₀ ((𝒪.framesP 𝒜 h hZ hd).Φ ⟨x.1, memL hZ hd x.2⟩).loop ε = 𝒪.sgn x * 𝒪.mu x - 1 := fun x => by
    rw [← 𝒪.czE_frames 𝒜 h x hε (hε' ⟨x.1, memL hZ hd x.2⟩), 𝒪.J_frames, 𝒪.loop_frames]
    have e1 : ((𝒪.framesP 𝒜 h hZ hd).Φ ⟨x.1, memL hZ hd x.2⟩).J₀ = sumCS (stdCS (n - 1)) := (hs ⟨x.1, memL hZ hd x.2⟩).1
    have e2 : ((𝒪.framesP 𝒜 h hZ hd).Φ ⟨x.1, memL hZ hd x.2⟩).loop = 𝒪.loop x := (hs ⟨x.1, memL hZ hd x.2⟩).2.1 x.2
    rw [e1, e2]; rfl
  rw [Finset.sum_congr rfl fun x _ => h3 x, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, finrank_euclideanSpace_fin, chernP]
  simp only [nsmul_eq_mul, mul_one]
  ring

/-- **The first Chern number relative to the trivializations `ψ_x` at the punctures.** On a component without punctures it is the degree of the bundle. -/
def c1 [Nonempty X.S] : ℤ := by
  classical
  exact
    let hZ := (exists_regular_points W).choose_spec
    have : Fintype (W.addP hZ.1 hZ.2.1).Γ := (W.addP hZ.1 hZ.2.1).finite.fintype
    𝒪.chernP 𝒜 h hZ.1 hZ.2.1 hZ.2.2.1

variable [Nonempty X.S] [Fintype W.Γ]

/-- **The index on the decaying sections**, without a condition on the components. -/
theorem index_orbits_all {ℓ : ℕ} {hℓ : 2 ≤ ℓ} (m : ℕ)
    {D : ScOperator (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) ((mapBundle 𝒜 h).sp ℓ hℓ)}
    (hD : ∀ m v y, (mapBundle 𝒜 h).ev hℓ m y (D m v) = (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) (fun z => sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m z v) y) :
    (D m).IsFredholm ∧ fredholmIndex (D m) =
      2 * n * (1 + X.conn.nodes.ncard - X.conn.arithGenus - W.D.ncard) - (n + 1) * W.Γ.ncard + ∑ x, 𝒪.sgn x * 𝒪.mu x + 2 * 𝒪.c1 𝒜 h := by
  classical
  have hZ := (exists_regular_points W).choose_spec
  let _ : Fintype (W.addP hZ.1 hZ.2.1).Γ := (W.addP hZ.1 hZ.2.1).finite.fintype
  have h1 := 𝒪.index_orbitsP 𝒜 h hZ.1 hZ.2.1 hZ.2.2.1 m hD
  have e : 𝒪.c1 𝒜 h = 𝒪.chernP 𝒜 h hZ.1 hZ.2.1 hZ.2.2.1 := rfl
  rw [e]; exact h1

/-- **It does not depend on the additional points.** -/
theorem c1_eq_chernP [Fintype (W.addP hZ hd).Γ] (hc : ∀ z : X.S, ∃ x ∈ (W.addP hZ hd).Γ, z ∈ connectedComponent x) : 𝒪.c1 𝒜 h = 𝒪.chernP 𝒜 h hZ hd hc := by
  obtain ⟨D, hD⟩ := exists_crOp (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (ℓ := 2) le_rfl
  have h1 := (𝒪.index_orbits_all 𝒜 h 0 hD).2
  have h2 := (𝒪.index_orbitsP 𝒜 h hZ hd hc 0 hD).2
  linarith

/-- If every component contains a puncture, it is the number of `index_orbits`. -/
theorem c1_eq_chern (hc : ∀ z : X.S, ∃ x ∈ W.Γ, z ∈ connectedComponent x) : 𝒪.c1 𝒜 h = 𝒪.chern 𝒜 h hc := by
  obtain ⟨D, hD⟩ := exists_crOp (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (ℓ := 2) le_rfl
  have h1 := (𝒪.index_orbits_all 𝒜 h 0 hD).2
  have h2 := (𝒪.index_orbits 𝒜 h hc 0 hD).2
  linarith

/-- **The index with all asymptotic constants**, without a condition on the components. -/
theorem index_full_all (D : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ) :
    (((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m)).IsFredholm ∧ fredholmIndex ((D.fields 𝒜 h).crFull (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m) =
      2 * n * (1 + X.conn.nodes.ncard - X.conn.arithGenus - W.D.ncard) - (n - 1) * W.Γ.ncard + ∑ x, 𝒪.sgn x * 𝒪.mu x + 2 * 𝒪.c1 𝒜 h := by
  obtain ⟨T, hT⟩ := exists_crOp (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ
  have hF := (isScFredholm_cr (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ ((isAsymptotic_mapBundle 𝒜 h 𝒪.hasOrbitEnds).exists_frame (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h)) hT).1
  have h1 := (index_add_const hF ((D.fields 𝒜 h).constOp (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ) fun m c x =>
    (D.fields 𝒜 h).crFull_eq (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ hT m c x).2 m
  refine ⟨h1.1, h1.2.trans ?_⟩
  have e : (finrank ℝ (W.Γ → ℝ × ℝ) : ℤ) = 2 * W.Γ.ncard := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Module.finrank_prod, Module.finrank_self]
    push_cast; rw [smul_eq_mul]; push_cast; ring
  rw [(𝒪.index_orbits_all 𝒜 h m hT).2, e]; ring

end OrbitData

namespace OrbitData

variable (𝒪 : OrbitData W J a u) (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The index of the linearized operator with the variations of the domain**, for a connected surface without nodal pairs, with or without punctures; `(S, j, Γ ∪ M)` may be stable or not. -/
theorem index_domain_all [ConnectedSpace X.S] (hN : W.D = ∅) {M : Set X.S} (hM : M.Finite) (hd : Disjoint W.Γ M) (D : PunctChoice W J a u) (𝒱 : DomainVar X.j (W.Γ ∪ M) V) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ T : ScOperator ((ScBanach.const V).prod ((ScBanach.const (W.Γ → ℝ × ℝ)).prod (EndSystem.EndBundle.sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))))) ((mapBundle 𝒜 h).sp ℓ hℓ),
      (∀ m (v : V) (c : W.Γ → ℝ × ℝ) (x : (EndSystem.EndBundle.sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) y, (mapBundle 𝒜 h).ev hℓ m y (T m (v, (c, x))) =
        (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) (fun z => EndSystem.EndBundle.sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m z x + (D.fields 𝒜 h).X c z) y + varForm 𝒜 a u (𝒱.A v).val y) ∧
      IsScFredholm T ∧ ∀ m, (T m).IsFredholm ∧ fredholmIndex (T m) - finrank ℝ (holFields X.j (W.Γ ∪ M)) =
        ∑ x ∈ 𝒪.pos, 𝒪.mu x - ∑ x ∈ 𝒪.neg, 𝒪.mu x + (n - 3) * (2 - 2 * X.genus - 𝒪.pos.card - 𝒪.neg.card) + 2 * 𝒪.c1 𝒜 h + 2 * M.ncard := by
  have hp : W.pts = W.Γ := by
    refine subset_antisymm (fun x hx => hx.resolve_right ?_) fun x hx => Or.inl hx
    rintro ⟨p, hp, _⟩; rw [hN] at hp; exact hp.elim
  obtain ⟨T, h1, h2, h3⟩ := 𝒱.exists_fullOp 𝒜 h 𝒪.hasOrbitEnds (hp.subset.trans subset_union_left) (D.fields 𝒜 h) hℓ
  refine ⟨T, h1, h2, fun m => ⟨(h3 m).1, ?_⟩⟩
  have e1 := (𝒪.index_full_all 𝒜 h D hℓ m).2
  have e2 := (finrank_H1_sub_holFields (X := X.conn) (W.finite.union hM)).2.2
  have e3 : (X.conn.nodes.ncard : ℤ) = X.conn.arithGenus - X.genus := by linarith [X.chi_conn]
  have e4 : ((W.Γ ∪ M).ncard : ℤ) = W.Γ.ncard + M.ncard := by rw [ncard_union_eq hd W.finite hM]; push_cast; rfl
  have e5 := 𝒱.finrank_eq
  have e6 := 𝒪.card_punct
  have e7 : (W.D.ncard : ℤ) = 0 := by rw [hN, ncard_empty]; rfl
  have e8 : (finrank ℝ V : ℤ) - finrank ℝ (holFields X.j (W.Γ ∪ M)) = 2 * (W.Γ.ncard + M.ncard) - 6 * (1 - X.genus) := by
    rw [e5, ← e4, ← X.chi_conn]; exact e2
  rw [(h3 m).2, e1, 𝒪.sum_sgn, e7, e3]
  have e9 : (finrank ℝ V : ℤ) = 2 * (W.Γ.ncard + M.ncard) - 6 * (1 - X.genus) + finrank ℝ (holFields X.j (W.Γ ∪ M)) := by linarith
  rw [e9, e6]
  ring

/-- **The index formula** (EGH, Proposition 1.7.1) for a connected surface with or without punctures, if `2 g + #Γ + r ≥ 3`: the linearized operator with all asymptotic constants and all variations of `(j, Γ ∪ M)` has the index
`Σ_{Γ₊} μ(P_x) - Σ_{Γ₋} μ(P_x) + (n - 3)(2 - 2 g - #Γ₊ - #Γ₋) + 2 c₁ + 2 r`. -/
theorem index_formula_all [ConnectedSpace X.S] (hN : W.D = ∅) {M : Set X.S} (hM : M.Finite) (hd : Disjoint W.Γ M) (hst : 3 ≤ 2 * X.genus + W.Γ.ncard + M.ncard) (D : PunctChoice W J a u)
    (𝒱 : DomainVar X.j (W.Γ ∪ M) V) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ∃ T : ScOperator ((ScBanach.const V).prod ((ScBanach.const (W.Γ → ℝ × ℝ)).prod (EndSystem.EndBundle.sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))))) ((mapBundle 𝒜 h).sp ℓ hℓ),
      (∀ m (v : V) (c : W.Γ → ℝ × ℝ) (x : (EndSystem.EndBundle.sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) y, (mapBundle 𝒜 h).ev hℓ m y (T m (v, (c, x))) =
        (mapBundle 𝒜 h).cr (mapTerm 𝒜 a u) (fun z => EndSystem.EndBundle.sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m z x + (D.fields 𝒜 h).X c z) y + varForm 𝒜 a u (𝒱.A v).val y) ∧
      IsScFredholm T ∧ ∀ m, (T m).IsFredholm ∧ fredholmIndex (T m) =
        ∑ x ∈ 𝒪.pos, 𝒪.mu x - ∑ x ∈ 𝒪.neg, 𝒪.mu x + (n - 3) * (2 - 2 * X.genus - 𝒪.pos.card - 𝒪.neg.card) + 2 * 𝒪.c1 𝒜 h + 2 * M.ncard := by
  obtain ⟨T, h1, h2, h3⟩ := 𝒪.index_domain_all 𝒜 h hN hM hd D 𝒱 hℓ
  refine ⟨T, h1, h2, fun m => ⟨(h3 m).1, ?_⟩⟩
  have e := (h3 m).2
  rw [X.holFields_eq_bot (W.finite.union hM) (by rw [ncard_union_eq hd W.finite hM]; omega), finrank_bot, Nat.cast_zero, sub_zero] at e
  exact e

end OrbitData

namespace Building

variable {d : WeightSequence J} {α : Building H 3 (d.δ 0).δ}

/-- **The index of the linearized operator of a building** of all classes, with all constants at the punctures, without a condition on the components. -/
theorem index_linearized_all [Nonempty α.dom.S] (hl : ∀ m, α.IsLevel d m) [Fintype (α.ends d).Γ] (𝒪 : OrbitData (α.ends d) J α.data.a α.data.u) (D : PunctChoice (α.ends d) J α.data.a α.data.u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (m : ℕ) : fredholmIndex ((D.fields 𝒜 (isSmoothCylMap hl)).crFull (isMatched_mapBundle 𝒜 _) (isZeroOrder_mapTerm 𝒜 _) hℓ m) =
      2 * n * (1 + α.dom.conn.nodes.ncard - α.dom.conn.arithGenus - (α.ends d).D.ncard) - (n - 1) * (α.ends d).Γ.ncard + ∑ x, 𝒪.sgn x * 𝒪.mu x + 2 * 𝒪.c1 𝒜 (isSmoothCylMap hl) :=
  (𝒪.index_full_all 𝒜 _ D hℓ m).2

end Building

end SFT
