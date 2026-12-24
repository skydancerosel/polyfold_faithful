import GWMemoir.General.BubbleTreeEnergyBound
import GWMemoir.General.ArithmeticGenus

/-!
# Bubble trees over nodal surfaces with unstable components

Memoir Section 4.1, Proposition 4.9.  The construction of bubble trees starts from a presentation
`Y_n ≅ S_{c_n}` by a fixed nodal surface `S`.  If some components of `S` are not stable, finitely many marked
points are added on `S`, outside the discs, such that all components become stable; they give marked points on the
surfaces `S_{c_n}`.  The bubble tree is constructed for the surfaces with these points, and then the additional
points are forgotten.  The convergence of the maps and of the surfaces does not depend on marked points.  In the
limit the map may be constant on unstable components.

## Main results

* `NodalSurface.keepMarks`, `GluedSeq.withMarks`, `GluedSeq.forgetMarks`: additional marked points.
* `exists_extended_marks`: additional marked points for which all components are stable.
* `BubbleLimit`: the convergence of the maps to `V` off the nodal points without loss of energy at the nodes;
  no condition of stability.
* **`GluedSeq.exists_bubbleLimit`**: the bubble tree over an arbitrary nodal surface `S`.
* `BubbleLimit.matching`, `BubbleLimit.neckData`, `BubbleLimit.neck_decay`,
  `BubbleLimit.neck_decay_derivatives`, `BubbleLimit.eventually_homologyClass_eq`.
* `BubbleLimit.toBubbleState`, **`BubbleLimit.exists_geometricConvergence`**: if the limit is not constant on
  the unstable components, it is a stable map.
* **`IsJHolMap.eq_of_mem_coordBall`**: a holomorphic map of a closed component into a chart ball is constant.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory Metric Function

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q} {m M : ℕ}

/-! ## 1. Additional marked points -/

/-- The surface with the marked points `i ∈ ι` only. -/
def NodalSurface.keepMarks (X : NodalSurface M) (ι : Fin m ↪ Fin M) : NodalSurface m :=
  X.setMarked (fun i => X.marked (ι i)) (X.marked.injective.comp ι.injective)
    fun i => X.marked_not_nodal (ι i)

/-- The small disk structure of the surface with fewer marked points. -/
def SmallDiskStructure.keepMarks {X : NodalSurface M} (𝒟 : SmallDiskStructure X) (ι : Fin m ↪ Fin M) :
    SmallDiskStructure (NodalSurface.keepMarks X ι) :=
  𝒟.withMarks _ _ _ fun i h => by
    obtain ⟨y, hy⟩ := SmallDiskStructure.mem_union.1 h
    exact SmallDiskStructure.marked_not_mem y (ι i) hy

/-- An isomorphism preserves the marked points `i ∈ ι`. -/
def keepMarksIso {X Y : NodalSurface M} (f : X.Iso Y) (ι : Fin m ↪ Fin M) :
    (NodalSurface.keepMarks X ι).Iso (NodalSurface.keepMarks Y ι) where
  φ := f.φ
  holo := f.holo
  marked i := f.marked (ι i)
  nodes := f.nodes

/-- **Additional marked points**, outside the discs, for which all components are stable. -/
theorem exists_extended_marks (X : NodalSurface m) (𝒟 : SmallDiskStructure X) :
    ∃ (N : ℕ) (z : Fin (m + N) → X.S) (hz : Injective z) (hzn : ∀ i, ∀ p ∈ X.nodes, z i ∉ p),
      (∀ i, z i ∉ 𝒟.union) ∧ (∀ i, z (Fin.castAdd N i) = X.marked i) ∧
        ∀ x, ¬ (X.setMarked z hz hzn).IsUnstableComponent x := by
  classical
  obtain ⟨A, hA, -, hd, hst⟩ := exists_stable_marking X 𝒟
  set B := A \ range X.marked with hB
  have hBf : B.Finite := hA.subset sdiff_subset
  have := hBf.to_subtype
  obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin B
  set w : Fin N → X.S := fun i => (e.symm i : X.S) with hw
  have hwB : ∀ i, w i ∈ B := fun i => (e.symm i).2
  have hwr : range w = B := by
    rw [hw, range_comp' Subtype.val e.symm, e.symm.range_eq_univ, image_univ, Subtype.range_coe]
  set z : Fin (m + N) → X.S := Fin.append X.marked w with hzdef
  have z1 : ∀ i, z (Fin.castAdd N i) = X.marked i := fun i => Fin.append_left _ _ i
  have z2 : ∀ i, z (Fin.natAdd m i) = w i := fun i => Fin.append_right _ _ i
  have hoff : ∀ i, z i ∉ 𝒟.union := fun i => by
    induction i using Fin.addCases with
    | left i =>
      rw [z1]; intro h
      obtain ⟨y, hy⟩ := SmallDiskStructure.mem_union.1 h
      exact SmallDiskStructure.marked_not_mem y i hy
    | right i => rw [z2]; exact fun h => disjoint_left.1 hd h (hwB i).1
  have hz : Injective z := fun i j hij => by
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => rw [z1, z1] at hij; rw [X.marked.injective hij]
      | right j => rw [z1, z2] at hij; exact absurd ⟨i, hij⟩ (hwB j).2
    | right i =>
      induction j using Fin.addCases with
      | left j => rw [z1, z2] at hij; exact absurd ⟨j, hij.symm⟩ (hwB i).2
      | right j =>
        rw [z2, z2] at hij
        rw [e.symm.injective (Subtype.ext hij)]
  have hzn : ∀ i, ∀ p ∈ X.nodes, z i ∉ p := fun i p hp h => hoff i
    (SmallDiskStructure.mem_union.2 ⟨⟨z i, p, hp, h⟩, SmallDiskStructure.self_mem_cdisk _ zero_le_one⟩)
  refine ⟨N, z, hz, hzn, hoff, z1, fun x hx => hst x ?_⟩
  have h1 : IsUnstableOn X (range z) (connectedComponent x) := hx
  refine h1.anti (fun a ha => ?_) (finite_range z)
  by_cases h : a ∈ range X.marked
  · obtain ⟨i, rfl⟩ := h; exact ⟨_, z1 i⟩
  · have : a ∈ range w := hwr ▸ ⟨ha, h⟩
    obtain ⟨i, rfl⟩ := this; exact ⟨_, z2 i⟩

namespace GluedSeq

variable {Y : ℕ → NodalSurface m}

/-- **The glued surfaces with other marked points** `z_i ∈ S`, outside the discs. -/
def markedSurf (D : GluedSeq Y) (z : Fin M → D.X.S) (hz : Injective z)
    (hzn : ∀ i, ∀ p ∈ D.X.nodes, z i ∉ p) (hoff : ∀ i, z i ∉ D.𝒟.union) (n : ℕ) : NodalSurface M :=
  (D.𝒟.withMarks z hz hzn hoff).glueC (D.c n) (D.k n) (D.agrees n)

/-- The presentation of the glued surfaces with the marked points `z_i`. -/
def withMarks (D : GluedSeq Y) (z : Fin M → D.X.S) (hz : Injective z)
    (hzn : ∀ i, ∀ p ∈ D.X.nodes, z i ∉ p) (hoff : ∀ i, z i ∉ D.𝒟.union) :
    GluedSeq (D.markedSurf z hz hzn hoff) where
  X := D.X.setMarked z hz hzn
  𝒟 := D.𝒟.withMarks z hz hzn hoff
  c := D.c
  k := D.k
  agrees := D.agrees
  iso _ := NodalSurface.Iso.refl _
  c_lim := D.c_lim
  k_lim := D.k_lim

/-- The surfaces with the marked points `z_i`, `i ∈ ι`, are isomorphic to the `Y_n`, if these are the marked
points of `S`. -/
def markedSurfIso (D : GluedSeq Y) (z : Fin M → D.X.S) (hz : Injective z)
    (hzn : ∀ i, ∀ p ∈ D.X.nodes, z i ∉ p) (hoff : ∀ i, z i ∉ D.𝒟.union) (ι : Fin m ↪ Fin M)
    (hι : ∀ i, z (ι i) = D.X.marked i) (n : ℕ) :
    (NodalSurface.keepMarks (D.markedSurf z hz hzn hoff n) ι).Iso (Y n) where
  φ := (D.iso n).φ
  holo := (D.iso n).holo
  marked i := by
    refine Eq.trans ?_ ((D.iso n).marked i)
    change (D.iso n).φ (D.𝒟.proj (D.c n) (z (ι i))) = (D.iso n).φ (D.𝒟.proj (D.c n) (D.X.marked i))
    rw [hι]
  nodes := (D.iso n).nodes

/-- **Forgetting marked points** in a presentation. -/
def forgetMarks {Y' : ℕ → NodalSurface M} (D : GluedSeq Y') (ι : Fin m ↪ Fin M)
    (F : ∀ n, (NodalSurface.keepMarks (Y' n) ι).Iso (Y n)) : GluedSeq Y where
  X := NodalSurface.keepMarks D.X ι
  𝒟 := D.𝒟.keepMarks ι
  c := D.c
  k := D.k
  agrees := D.agrees
  iso n := NodalSurface.Iso.trans (X := (D.𝒟.keepMarks ι).glueC (D.c n) (D.k n) (D.agrees n))
    (keepMarksIso (D.iso n) ι) (F n)
  c_lim := D.c_lim
  k_lim := D.k_lim

end GluedSeq

/-- **The maps on the surfaces with more marked points** are again a holomorphic sequence. -/
theorem IsHolSeq.keepMarks {Y : ℕ → NodalSurface m} {Y' : ℕ → NodalSurface M} {U : ∀ n, (Y n).S → Q}
    {C : ℝ≥0∞} (hU : IsHolSeq om J U C) (ι : Fin m ↪ Fin M)
    (F : ∀ n, (NodalSurface.keepMarks (Y' n) ι).Iso (Y n)) :
    IsHolSeq om J (Y := Y') (fun n p => U n ((F n).φ p)) C := by
  have key : ∀ n φ, P1soHolChart (Y' n) φ → IsJHol J (fun z => U n ((F n).φ (φ.symm z))) φ.target ∧
      energy om J (fun z => U n ((F n).φ (φ.symm z))) φ.target ≤ C := fun n φ hφ => by
    let φ' : OpenPartialHomeomorph (NodalSurface.keepMarks (Y' n) ι).S ℂ := φ
    have h1 : P1soHolChart (NodalSurface.keepMarks (Y' n) ι) φ' := ⟨hφ.smooth, hφ.smooth_symm, hφ.holo⟩
    have h2 := iso_holChart₂ (F n).symm h1
    set χ := (F n).symm.φ.toHomeomorph.toOpenPartialHomeomorph.trans φ' with hχ
    have h3 : φ.target ⊆ χ.target := fun z hz => by
      rw [hχ, OpenPartialHomeomorph.trans_target]; exact ⟨hz, trivial⟩
    exact ⟨(hU.hol n χ h2).mono h3, (energy_mono _ h3).trans (hU.energy_le n χ h2)⟩
  refine ⟨hU.ne_top, fun n φ hφ => (key n φ hφ).1, fun n φ hφ => (key n φ hφ).2, fun n y => ?_⟩
  have h1 : s(y.1, (partner y).1) ∈ (Y' n).nodes := pair_mem y
  have h2 : s((F n).φ y.1, (F n).φ (partner y).1) ∈ (Y n).nodes := by
    rw [← (F n).nodes]; exact ⟨_, h1, rfl⟩
  have h3 := mem_nodalPts_of_mem_nodes h2
  have h4 := hU.matching n ⟨_, h3.1⟩
  rwa [← (mem_nodes_iff (x := ⟨_, h3.1⟩) (y := ⟨_, h3.2⟩)).1 h2] at h4

/-! ## 2. The limit -/

/-- **The limit of a bubble tree**, without conditions of stability: the maps `U_n`, read on `S`, converge to the
`J`-holomorphic map `V` off the nodal points, and no energy is lost at the nodal points. -/
structure BubbleLimit (om : SymplecticForm E Q) (J : AlmostComplexStructure E Q) {Y : ℕ → NodalSurface m}
    (U : ∀ n, (Y n).S → Q) (D : GluedSeq Y) (V : D.X.S → Q) : Prop where
  hol : IsJHolMap J D.X V
  conv : ∀ p, p ∉ nodalPts D.X → SmoothConvAt E2 E atTop (D.pull U) V p
  neck : ∀ y : nodalPts D.X, LimMass (D.neckEnergy om J U y.1 (D.𝒟.chart y)) 0

variable {ε : ℝ} {Y : ℕ → NodalSurface m} {U : ∀ n, (Y n).S → Q} {C : ℝ≥0∞} {D : GluedSeq Y} {V : D.X.S → Q}

/-- A final state of a bubble tree. -/
lemma BubbleState.bubbleLimit {Ψ : D.X.S → OpenPartialHomeomorph D.X.S ℂ} {M : D.X.S → ℝ≥0∞}
    (h : BubbleState om J ε U D V ∅ Ψ M) : BubbleLimit om J U D V :=
  ⟨h.hol, fun p hp => h.conv p (Finset.notMem_empty p) hp, fun y => h.neck y (Finset.notMem_empty y.1)⟩

namespace BubbleLimit

/-- A subsequence. -/
lemma comp (h : BubbleLimit om J U D V) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    BubbleLimit om J (fun n => U (φ n)) (D.comp hφ) V :=
  ⟨h.hol, fun p hp => (h.conv p hp).comp_index hφ.tendsto_atTop, fun y => (h.neck y).comp hφ.tendsto_atTop⟩

/-- **A limit which is not constant on the unstable components** is a final state of a bubble tree. -/
theorem toBubbleState (h : BubbleLimit om J U D V)
    (hst : ∀ x, D.X.IsUnstableComponent x → ∃ y ∈ connectedComponent x, V y ≠ V x)
    (Ψ : D.X.S → OpenPartialHomeomorph D.X.S ℂ) (M : D.X.S → ℝ≥0∞) : BubbleState om J ε U D V ∅ Ψ M where
  hol := h.hol
  conv p _ hp := h.conv p hp
  disk p hp := absurd hp (Finset.notMem_empty p)
  disj := by simp
  struct p hp := absurd hp (Finset.notMem_empty p)
  mass p hp := absurd hp (Finset.notMem_empty p)
  neck y _ := h.neck y
  stable x hx := hst x (by rw [Finset.coe_empty] at hx; exact unstableWith_empty.1 hx)

/-- Additional marked points make every limit a final state. -/
theorem exists_marked_state (h : BubbleLimit om J U D V) (hU : IsHolSeq om J U C) (ε : ℝ)
    (Ψ : D.X.S → OpenPartialHomeomorph D.X.S ℂ) (M : D.X.S → ℝ≥0∞) :
    ∃ (N : ℕ) (z : Fin (m + N) → D.X.S) (hz : Injective z) (hzn : ∀ i, ∀ p ∈ D.X.nodes, z i ∉ p)
      (hoff : ∀ i, z i ∉ D.𝒟.union),
      BubbleState om J ε (Y := D.markedSurf z hz hzn hoff) (fun n p => U n ((D.iso n).φ p))
        (D.withMarks z hz hzn hoff) V ∅ Ψ M ∧
      IsHolSeq om J (Y := D.markedSurf z hz hzn hoff) (fun n p => U n ((D.iso n).φ p)) C := by
  obtain ⟨N, z, hz, hzn, hoff, z1, hst⟩ := exists_extended_marks D.X D.𝒟
  refine ⟨N, z, hz, hzn, hoff, ?_, hU.keepMarks (Fin.castAddEmb N)
    (D.markedSurfIso z hz hzn hoff (Fin.castAddEmb N) z1)⟩
  have h1 : BubbleLimit om J (Y := D.markedSurf z hz hzn hoff) (fun n p => U n ((D.iso n).φ p))
      (D.withMarks z hz hzn hoff) V :=
    ⟨fun φ hφ => h.hol φ ⟨hφ.smooth, hφ.smooth_symm, hφ.holo⟩, h.conv, h.neck⟩
  exact h1.toBubbleState (fun x hx => absurd hx (hst x)) Ψ M

end BubbleLimit

/-- **Bubble trees over an arbitrary nodal surface.**  Let `Y_n` be glued from a nodal surface `S`, with structures
`k_n → j` and parameters `c_n → 0`, and let `U_n : Y_n → Q` be `J`-holomorphic maps of bounded energy.  Then for a
subsequence the surfaces `Y_n` are glued from a nodal surface with a `J`-holomorphic map `V`, the maps converge to
`V` off the nodal points, and no energy is lost.  The components of `S` need not be stable; then `V` may be
constant on unstable components. -/
theorem GluedSeq.exists_bubbleLimit [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) (D : GluedSeq Y)
    (hU : IsHolSeq om J U C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (D' : GluedSeq fun n => Y (φ n)) (V : D'.X.S → Q),
      BubbleLimit om J (fun n => U (φ n)) D' V := by
  obtain ⟨ε, hε0, hε⟩ := exists_isSmallEnergy (om := om) hJ
  obtain ⟨N, z, hz, hzn, hoff, z1, hst⟩ := exists_extended_marks D.X D.𝒟
  set F := D.markedSurfIso z hz hzn hoff (Fin.castAddEmb N) z1 with hF
  obtain ⟨φ, hφ, D₁, V, Ψ, M, h⟩ := (D.withMarks z hz hzn hoff).exists_final_state hJ (hε ε hε0 le_rfl)
    (hU.keepMarks (Fin.castAddEmb N) F) hst
  exact ⟨φ, hφ, D₁.forgetMarks (Fin.castAddEmb N) fun n => F (φ n), V,
    fun ψ hψ => h.hol ψ ⟨hψ.smooth, hψ.smooth_symm, hψ.holo⟩,
    fun p hp => h.conv p (Finset.notMem_empty p) hp, fun y => h.neck y (Finset.notMem_empty y.1)⟩

namespace BubbleLimit

/-! ## 3. Properties of the limit -/

/-- **The limit takes equal values at the points of a nodal pair.** -/
theorem matching [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) (h : BubbleLimit om J U D V)
    (hU : IsHolSeq om J U C) (y : nodalPts D.X) : V y.1 = V (partner y).1 := by
  obtain ⟨ε, hε0, hε⟩ := exists_isSmallEnergy (om := om) hJ
  obtain ⟨N, z, hz, hzn, hoff, h1, h2⟩ := h.exists_marked_state hU ε
    (fun _ => D.𝒟.chart y) 0
  exact h1.matching hJ (hε ε hε0 le_rfl) h2 y

/-- The maps on a neck. -/
theorem neckData (h : BubbleLimit om J U D V) (hU : IsHolSeq om J U C) (y : nodalPts D.X) :
    BubbleNeckData om J (fun n z => D.pull U n ((D.𝒟.chart y).symm z)) (fun n => ‖(D.c n).at' y‖) 1
      (fun z => V ((D.𝒟.chart y).symm z)) 0 :=
  D.neckData_of_conv hU h.hol h.conv y (h.neck y)

/-- **Decay on the necks**, with every rate `ν < 1`. -/
theorem neck_decay [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) (Λ : ActionCover om J)
    (h : BubbleLimit om J U D V) (hU : IsHolSeq om J U C) (y : nodalPts D.X) {ν : ℝ}
    (hν : 0 < ν) (hν' : ν < 1) : ∃ C' : ℝ, 0 < C' ∧ ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧
      ∀ᶠ n in atTop, ∃ q ∈ Λ.I,
        (∀ z : ℂ, z ≠ 0 → 48 * (‖(D.c n).at' y‖ / ρ) ≤ ‖z‖ → 48 * ‖z‖ ≤ ρ →
          D.pull U n ((D.𝒟.chart y).symm z) ∈ Λ.inner q ∧
          ‖z‖ * Real.sqrt (energyDensity om J (fun z => D.pull U n ((D.𝒟.chart y).symm z)) z) ≤
            C' * η * max (‖(D.c n).at' y‖ / ρ / ‖z‖) (‖z‖ / ρ) ^ ν) ∧
        ∀ θ : ℝ, 0 < θ → 48 * θ ≤ 1 → ∀ z w : ℂ, z ≠ 0 → w ≠ 0 →
          ‖(D.c n).at' y‖ / ρ ≤ θ * ‖z‖ → ‖(D.c n).at' y‖ / ρ ≤ θ * ‖w‖ → ‖z‖ ≤ θ * ρ → ‖w‖ ≤ θ * ρ →
          ‖chartAt E q (D.pull U n ((D.𝒟.chart y).symm z)) -
            chartAt E q (D.pull U n ((D.𝒟.chart y).symm w))‖ ≤ C' * η * θ ^ ν := by
  obtain ⟨N, z, hz, hzn, hoff, h1, h2⟩ := h.exists_marked_state hU 1 (fun _ => D.𝒟.chart y) 0
  exact h1.neck_decay hJ Λ h2 y hν hν'

/-- **Decay of all derivatives on the necks**, with every rate `μ < 2π`. -/
theorem neck_decay_derivatives [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J)
    (Λ : ActionCover om J) (h : BubbleLimit om J U D V) (hU : IsHolSeq om J U C) (y : nodalPts D.X)
    {μ : ℝ} (hμ : 0 < μ) (hμ' : μ < 2 * Real.pi) : ∃ C' : ℕ → ℝ, (∀ i, 0 ≤ C' i) ∧ ∀ η : ℝ, 0 < η →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ ∀ᶠ n in atTop, ∃ q ∈ Λ.I, ∀ a' : ℝ, ‖(D.c n).at' y‖ / ρ < a' →
        radLog (ρ / 2) + 2 ≤ radLog a' → ∀ ζ : ℂ, ζ.re ∈ Icc (radLog (ρ / 2) + 1) (radLog a' - 1) →
          D.pull U n ((D.𝒟.chart y).symm (cylMap ζ)) ∈ Λ.inner q ∧ ∀ i,
          ‖iteratedFDeriv ℝ i (fderiv ℝ (chartRead (E := E) q
              fun ζ => D.pull U n ((D.𝒟.chart y).symm (cylMap ζ)))) ζ‖ ≤
            C' i * η * Real.exp (-(μ * min (ζ.re - radLog (ρ / 2)) (radLog a' - ζ.re))) := by
  obtain ⟨N, z, hz, hzn, hoff, h1, h2⟩ := h.exists_marked_state hU 1 (fun _ => D.𝒟.chart y) 0
  exact h1.neck_decay_derivatives hJ Λ h2 y hμ hμ'

/-- **`[U_n] = [V]` for large `n`.** -/
theorem eventually_homologyClass_eq [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J)
    (h : BubbleLimit om J U D V) (hU : IsHolSeq om J U C) :
    ∀ᶠ n in atTop, (punctAdm_of_contMDiff (X := Y n) (hU.contMDiff n) ∅).homologyClass =
      (punctAdm_of_contMDiff (X := D.X) h.hol.contMDiff_one ∅).homologyClass := by
  obtain ⟨ε, hε0, hε⟩ := exists_isSmallEnergy (om := om) hJ
  exact D.eventually_homologyClass_eq_of_hol (hε ε hε0 le_rfl) hU h.hol (h.matching hJ hU) h.conv h.neck

/-- **A limit which is not constant on the unstable components is a stable map**, and the maps converge to it
geometrically. -/
theorem exists_geometricConvergence [CompactSpace Q] [T2Space Q] (hJ : IsCompatible om J) {k : ℕ} (hk : 3 ≤ k)
    {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 2 * Real.pi) {αs : ℕ → StableMap om m k δ}
    {D : GluedSeq fun n => (αs n).dom} {V : D.X.S → Q} (h : BubbleLimit om J (fun n => (αs n).u) D V)
    (hU : IsHolSeq om J (fun n => (αs n).u) C)
    (hst : ∀ x, D.X.IsUnstableComponent x → ∃ y ∈ connectedComponent x, V y ≠ V x) :
    ∃ α : StableMap om m k δ, IsJHolMap J α.dom α.u ∧ Nonempty (GeometricConvergence J αs α) := by
  classical
  obtain ⟨ε, hε0, hε⟩ := exists_isSmallEnergy (om := om) hJ
  obtain ⟨φ₀⟩ : Nonempty (OpenPartialHomeomorph D.X.S ℂ) := by
    obtain ⟨q⟩ := D.X.connected.toNonempty
    induction q using Quot.ind with
    | _ x => exact ⟨(p1so_exists_holChart D.X x).choose⟩
  have h' : BubbleState om J ε (fun n => (αs n).u) D V ∅ (fun _ => φ₀) 0 := h.toBubbleState hst _ _
  set T := h'.toStableMap hJ (hε ε hε0 le_rfl) hU hk hδ hδ' with hT
  exact ⟨⟨D.X, V, T.continuous, T.nodal, T.regular, T.matching, T.area_nonneg, T.stable⟩, h.hol,
    ⟨GeometricConvergence.ofBubbleState D h' T.continuous T.nodal T.regular T.matching T.area_nonneg T.stable⟩⟩

end BubbleLimit

/-! ## 4. Maps into a chart ball -/

/-- **A `J`-holomorphic map which maps a closed component into a ball of a chart is constant on it.** -/
theorem IsJHolMap.eq_of_mem_coordBall [T2Space Q] (hJ : IsTame om J) {X : NodalSurface m} {V : X.S → Q}
    (h : IsJHolMap J X V) {x : X.S} {q : Q} {e : E} {R : ℝ} (hR : ball e R ⊆ (extChartAt 𝓘(ℝ, E) q).target)
    (hV : ∀ y ∈ connectedComponent x, V y ∈ coordBall E q e R) : ∀ y ∈ connectedComponent x, V y = V x := by
  classical
  by_contra hcon
  push Not at hcon
  have hpos := h.area_pos hJ hcon
  have hC := isClopen_component x
  -- the map which is constant off the component
  set w : X.S → Q := fun p => if p ∈ connectedComponent x then V p else V x with hw
  have w1 : ∀ p ∈ connectedComponent x, w =ᶠ[𝓝 p] V := fun p hp => by
    filter_upwards [hC.isOpen.mem_nhds hp] with p' hp' using if_pos hp'
  have w2 : ∀ p ∉ connectedComponent x, w =ᶠ[𝓝 p] fun _ => V x := fun p hp => by
    filter_upwards [hC.isClosed.isOpen_compl.mem_nhds hp] with p' hp' using if_neg hp'
  have hws : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 w := fun p => by
    by_cases hp : p ∈ connectedComponent x
    · exact (h.contMDiff_one p).congr_of_eventuallyEq (w1 p hp)
    · exact contMDiffAt_const.congr_of_eventuallyEq (w2 p hp)
  have hcs : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 fun _ : X.S => V x := contMDiff_const
  have hcl := homologyClass_eq_of_chart (punctAdm_of_contMDiff hws ∅) (punctAdm_of_contMDiff hcs ∅) q hR
    hC.isClosed hC.isOpen subset_rfl (fun y hy => by rw [(w1 y hy).self_of_nhds]; exact hV y hy)
    (fun y _ => hV x mem_connectedComponent) fun y hy => (w2 y hy).self_of_nhds
  have hp0 : ∀ {u u' : X.S → Q} {p : X.S}, u =ᶠ[𝓝 p] u' → p1naPull X om u p = p1naPull X om u' p :=
    fun {u u' p} he => by rw [p1naPull, p1naPull, he.mfderiv_eq, he.self_of_nhds]
  have hc0 : ∀ p, p1naPull X om (fun _ => V x) p = 0 := fun p => by
    ext a b
    have h1 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) (fun _ : X.S => V x) p = 0 := mfderiv_const
    rw [p1naPull, h1]
    change om.form (V x) (0 : E) (0 : E) = 0
    rw [map_zero]
  have e1 : p1naPull X om w = (connectedComponent x).indicator (p1naPull X om V) := by
    funext p
    by_cases hp : p ∈ connectedComponent x
    · rw [indicator_of_mem hp, hp0 (w1 p hp)]
    · rw [indicator_of_notMem hp, hp0 (w2 p hp), hc0]
  have e2 : areaOn X om w univ = X.area om V x := by
    rw [areaOn, indicator_univ, e1]; rfl
  have e3 : areaOn X om (fun _ => V x) univ = 0 := by
    rw [areaOn, indicator_univ, funext hc0]; exact surfaceIntegral_zero
  rw [← e2, areaOn_univ_eq (punctAdm_of_contMDiff hws ∅), hcl, ← areaOn_univ_eq, e3] at hpos
  exact lt_irrefl _ hpos

end GWMemoir.General
