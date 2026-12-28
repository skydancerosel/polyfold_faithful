import SFT.Compactness.ClosedComponents
import SFT.Compactness.LimitOffSequence

/-!
# The contraction of components without area, for holomorphic buildings

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), Section 10.2.  Let the surfaces `Y_n` carry holomorphic buildings of energy at most `Λ`, whose special points are those of `Y_n` and whose unstable components are not
constant (Stab 2 of 7.2).  Then the properties `UnstableGap` and `ClosedGap` hold, and `LimitData.exists_contraction` needs no further hypotheses.  The statements and the proofs are ours.

* **`exists_unstableGap`**: the area gap for the unstable components, with a constant which depends on `J` and `Λ` only.
* **`closedGap`**: closed curves of small area.
* **`LimitData.exists_contraction_buildings`**: after a subsequence and a change of the limit surface, an unstable component without area is a component of each `Y_n`, a trivial cylinder.
* **`exists_contracted`**: each sequence of stable buildings of given genus with bounded energy has a subsequence with contracted limit data, on the surfaces with their own ordered points.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff ENNReal
open GWMemoir GWMemoir.General SFT.Orbit

noncomputable section

namespace SFT.Compactness

variable {M : ℕ} {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S] [∀ n, BorelSpace (Y n).S] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {k : ℕ} {H : StableHamiltonian E Q k} {J : H.CompatibleJ} {Λ Λ' : ℝ}
  {B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))}

attribute [local instance] ofNodalMeasurable ofNodalBorel

/-- **The gap for the unstable components.** -/
theorem exists_unstableGap (J : H.CompatibleJ) (hn : 2 ≤ k) (hN : H.IsNondegenerate) (Λ : ℝ) : ∃ ħ : ℝ≥0∞, 0 < ħ ∧ ∀ {M : ℕ} {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S] [∀ n, BorelSpace (Y n).S] {B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))},
    (∀ n, (B n).IsCurveBuilding J) → (∀ n, (B n).EnergyLE Λ) → (∀ n, (B n).special = (Y n).special) → (∀ n x, (B n).IsConstOn x → ¬ (B n).IsUnstable x) → UnstableGap Y (fun n => (B n).areaMeasure) ħ := by
  obtain ⟨ħ, hħ, key⟩ := exists_sphere_gap J hn hN Λ
  refine ⟨ENNReal.ofReal ħ, ENNReal.ofReal_pos.2 hħ, fun {M Y _ _ B} hB hΛ hs hst => ⟨fun n y h1 h2 h3 => ?_, fun n y h1 h2 => ?_⟩⟩
  · exact key (NodedSurface.ofNodal (Y n)) (B n) (hB n) (hΛ n) y h1 (by rw [hs n]; exact h2) h3
  · have h3 : (B n).IsUnstable y := by
      have h4 : (B n).special ∩ connectedComponent (α := (NodedSurface.ofNodal (Y n)).S) y = (Y n).special ∩ connectedComponent y := by rw [hs n]; rfl
      exact h1.imp (fun h => ⟨h.1, h4 ▸ h.2⟩) fun h => ⟨h.1, h4 ▸ h.2⟩
    have h5 := (isVertCyl_of_area_eq_zero (hB n) hn hN (hst n) h3 h2).2
    rw [hs n] at h5; exact h5

/-- **Closed curves of small area.** -/
theorem closedGap (hn : 2 ≤ k) (hN : H.IsNondegenerate) (hB : ∀ n, (B n).IsCurveBuilding J) (hΛ : ∀ n, (B n).EnergyLE Λ') (hP : ∀ n, (B n).punct ⊆ (Y n).special) (hH : HolSeq J Y (fun n => (B n).a) (fun n => (B n).u) (fun n => (B n).areaMeasure) Λ) :
    ClosedGap E Y (fun n => (B n).a) (fun n => (B n).u) fun n => (B n).areaMeasure := fun φ _ _ _ _ _ h _ hall hun hV hno =>
  exists_area_zero_of_closed (Y := fun n => Y (φ n)) (B := fun n => B (φ n)) hn hN (fun n => hB (φ n)) (fun n => hΛ (φ n)) (fun n => hP (φ n)) (hH.comp φ) h hall hun hV hno

/-- **The contraction of the components without area, for buildings.** -/
theorem LimitData.exists_contraction_buildings (hn : 2 ≤ k) (hN : H.IsNondegenerate) (hB : ∀ n, (B n).IsCurveBuilding J) (hΛ : ∀ n, (B n).EnergyLE Λ') (hs : ∀ n, (B n).special = (Y n).special) (hst : ∀ n x, (B n).IsConstOn x → ¬ (B n).IsUnstable x)
    (hH : HolSeq J Y (fun n => (B n).a) (fun n => (B n).u) (fun n => (B n).areaMeasure) Λ) {D : GluedSeq Y} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q}
    (h : LimitData (E := E) D (fun n => (B n).a) (fun n => (B n).u) (fun n => (B n).areaMeasure) σ a₀ u₀) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (D' : GluedSeq fun n => Y (φ n)) (σ' : ℕ → D'.X.S → ℝ) (a₁ : D'.X.S → ℝ) (u₁ : D'.X.S → Q),
      LimitData (E := E) D' (fun n => (B (φ n)).a) (fun n => (B (φ n)).u) (fun n => (B (φ n)).areaMeasure) σ' a₁ u₁ ∧ Contracted D' (fun n => (B (φ n)).areaMeasure) ∧ Nat.card (ConnectedComponents D'.X.S) ≤ Nat.card (ConnectedComponents D.X.S) := by
  obtain ⟨ħ, hħ, key⟩ := exists_unstableGap J hn hN Λ'
  exact h.exists_contraction (fun n y => areaMeasure_singleton (B n) y) (pointLimit J) hH hħ (key hB hΛ hs hst) (closedGap hn hN hB hΛ (fun n => (BuildingData.punct_subset_special).trans (hs n).le) hH)

/-- The special points of the surface of a building with its own ordered points, after the added points are forgotten. -/
theorem special_keepMarks {F : OrderedBuilding H J} {T : List F.X.S} {M M' : ℕ} (hT : F.IsAdded T M) (hM : M' ≤ M) (hl : (F.marks ++ F.negs ++ F.poss).length = M') :
    (NodalSurface.keepMarks (F.toNodal hT) (Fin.castLEEmb hM)).special = F.B.special := by
  ext x
  have h1 : x ∈ range (NodalSurface.keepMarks (F.toNodal hT) (Fin.castLEEmb hM)).marked ↔ x ∈ F.marks ++ F.negs ++ F.poss := by
    have h2 : ∀ (i : ℕ) (hi : i < M'), (NodalSurface.keepMarks (F.toNodal hT) (Fin.castLEEmb hM)).marked ⟨i, hi⟩ = (F.marks ++ F.negs ++ F.poss)[i]'(hl ▸ hi) := fun i hi => by
      change (F.marks ++ F.negs ++ F.poss ++ T)[i]'_ = _
      exact List.getElem_append_left _
    constructor
    · rintro ⟨⟨i, hi⟩, rfl⟩
      rw [h2 i hi]; exact List.getElem_mem _
    · intro h
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
      exact ⟨⟨i, hl ▸ hi⟩, h2 i _⟩
  have h3 : ∀ x : F.X.S, x ∈ F.marks ++ F.negs ++ F.poss ↔ x ∈ F.B.neg ∪ F.B.mark ∪ F.B.pos := fun x => by
    simp only [List.mem_append, F.mem_marks, F.mem_negs, F.mem_poss, mem_union]; tauto
  exact or_congr (h1.trans (h3 x)) Iff.rfl

/-- **Contracted limit data exist** for a subsequence of each sequence of stable buildings of genus `g` with `μ` marked points, of bounded energy.  The surfaces are those of the buildings with their own ordered points; the points which are added to obtain the limit surface are forgotten. -/
theorem exists_contracted (J : H.CompatibleJ) (hn : 2 ≤ k) (hN : H.IsNondegenerate) (g : ℤ) (μ : ℕ) (Λ : ℝ) (F : ℕ → OrderedBuilding H J) (hF : ∀ i, (F i).HasSignature g μ ∧ (F i).B.EnergyLE Λ) :
    ∃ κ, StrictMono κ ∧ ∃ (M M' : ℕ) (T : ∀ i, List (F (κ i)).X.S) (hT : ∀ i, (F (κ i)).IsAdded (T i) M) (ι : Fin M' ↪ Fin M) (D : GluedSeq fun i => NodalSurface.keepMarks ((F (κ i)).toNodal (hT i)) ι) (σ : ℕ → D.X.S → ℝ) (a₀ : D.X.S → ℝ) (u₀ : D.X.S → Q),
      (∀ i, (NodalSurface.keepMarks ((F (κ i)).toNodal (hT i)) ι).special = (F (κ i)).B.special) ∧
        LimitData (E := E) D (fun i => (F (κ i)).B.a) (fun i => (F (κ i)).B.u) (fun i => (F (κ i)).areaOn (hT i)) σ a₀ u₀ ∧ Contracted D fun i => (F (κ i)).areaOn (hT i) := by
  obtain ⟨N₀, hN₀'⟩ := exists_top_bound hn hN J g μ Λ
  have hN₀ : ∀ i, (F i).B.top ≤ N₀ := fun i => hN₀' (F i) (hF i).1 (hF i).2
  obtain ⟨κ, hκ, M, p, q, T, hT, D, σ, a₀, u₀, fl, orb, l₁, l₂, l₃⟩ := exists_limitOff_noNeckLoss J hn hN g μ Λ F hF
  have hl : ∀ i, ((F (κ i)).marks ++ (F (κ i)).negs ++ (F (κ i)).poss).length = μ + p + q := fun i => by
    rw [List.length_append, List.length_append, (hF (κ i)).1.marked, (l₂ i).1, (l₂ i).2]
  have hM : μ + p + q ≤ M := by
    have h1 := (hT 0).length
    rw [OrderedBuilding.points, List.length_append, hl 0] at h1
    omega
  set ι : Fin (μ + p + q) ↪ Fin M := Fin.castLEEmb hM with hι
  have hsp : ∀ i, (NodalSurface.keepMarks ((F (κ i)).toNodal (hT i)) ι).special = (F (κ i)).B.special := fun i => special_keepMarks (hT i) hM (hl i)
  have hc : ∀ i, (F (κ i)).IsAdded [] (μ + p + q) := fun i => ⟨(hT i).connected, List.nodup_nil, fun x hx => absurd hx List.not_mem_nil, by rw [OrderedBuilding.points, List.append_nil, hl i]⟩
  have h0 := holSeq_toNodal hn hN (F := fun i => F (κ i)) (fun i => (hF (κ i)).2) (fun i => hN₀ (κ i)) hc
  have hs : ∀ i, ((F (κ i)).toNodal (hc i)).special ⊆ (NodalSurface.keepMarks ((F (κ i)).toNodal (hT i)) ι).special := fun i x hx => by
    rw [hsp i]
    exact (((F (κ i)).mem_special_toNodal (hc i)).1 hx).resolve_right List.not_mem_nil
  have hhol : HolSeq J (fun i => NodalSurface.keepMarks ((F (κ i)).toNodal (hT i)) ι) (fun i => (F (κ i)).B.a) (fun i => (F (κ i)).B.u) (fun i => (F (κ i)).areaOn (hT i)) ((N₀ + 1) * Λ) :=
    ⟨fun i y hy => h0.hol i y fun h => hy (hs i h), fun i φ hφ A hA hAt hd => h0.area i φ hφ A hA hAt (hd.mono_right (hs i)), fun i φ hφ A hA hAt hd => h0.energy i φ hφ A hA hAt (hd.mono_right (hs i))⟩
  have hν : ∀ i y, (F (κ i)).areaOn (hT i) {y} = 0 := fun i y => by
    let _ : MeasurableSpace (F (κ i)).X.S := borel _
    have _ : BorelSpace (F (κ i)).X.S := ⟨rfl⟩
    exact areaMeasure_singleton (F (κ i)).B y
  have l₄ : LimitData (E := E) D (fun i => (F (κ i)).B.a) (fun i => (F (κ i)).B.u) (fun i => (F (κ i)).areaOn (hT i)) σ a₀ u₀ :=
    ⟨l₁.shift, fun p h1 h2 => l₁.conv_a p (by rintro (h | h); exacts [h2 h, h1 h]), fun p h1 h2 => l₁.conv_u p (by rintro (h | h); exacts [h2 h, h1 h]), l₃⟩
  have hb : ∀ i, BorelSpace (NodalSurface.keepMarks ((F (κ i)).toNodal (hT i)) ι).S := fun i => ⟨rfl⟩
  obtain ⟨a₁, u₁, -, l₅⟩ := l₄.exists_forget' (J := J) hν ι (Λ := (N₀ + 1) * Λ) fun i hi => (hhol.exists_on (D.forget ι).presentation (p := D.X.marked i) (by
    rintro (⟨j, hj⟩ | h)
    exacts [hi ⟨j, D.X.marked.injective hj⟩, D.X.marked_not_nodal i _ h.choose_spec.1 h.choose_spec.2])).imp fun W hW => ⟨hW.1, hW.2.hol, hW.2.area, hW.2.energy⟩
  obtain ⟨φ, hφ, D', σ', a₂, u₂, h1, h2, -⟩ := LimitData.exists_contraction_buildings (Y := fun i => NodalSurface.keepMarks ((F (κ i)).toNodal (hT i)) ι) (B := fun i => (F (κ i)).B) hn hN (fun i => (F (κ i)).curve) (fun i => (hF (κ i)).2)
    (fun i => (hsp i).symm) (fun i => (hF (κ i)).1.stable.2) hhol l₅
  exact ⟨κ ∘ φ, hκ.comp hφ, M, μ + p + q, fun i => T (φ i), fun i => hT (φ i), ι, D', σ', a₂, u₂, fun i => hsp (φ i), h1, h2⟩

end SFT.Compactness
