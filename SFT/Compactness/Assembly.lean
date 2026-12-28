import SFT.Compactness.ContractedAdjusted
import SFT.Compactness.ContractionBuildings
import SFT.Compactness.CylinderTranslate
import SFT.Compactness.FloorInduction
import SFT.Compactness.GluedPubForms
import SFT.Compactness.LevelsProof
import SFT.Compactness.LimitGlue
import SFT.Compactness.LimitOffSequence
import SFT.Compactness.MarkedDiscsExist
import SFT.Compactness.NullLimit
import SFT.Compactness.PointLimit
import SFT.Compactness.SpecialPoints

/-!
# The compactness theorem from the existence of floors

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), Theorem 10.1 and its proof in Section 10.2.

The theorem, for the symplectization of a closed manifold with a stable Hamiltonian structure whose periodic orbits are non-degenerate: a sequence of stable connected holomorphic buildings of genus `g` with `μ` marked points and bounded energy has a subsequence which converges to a stable holomorphic building of the same genus and the same number of marked points. Here the marked points and the free punctures are ordered, and the limit keeps the order (`OrderedCompactness J`).

**The hypothesis of this file** is `LimitHasFloors J`, that is `FloorsExist` for the embeddings and rates which occur: after passing to a subsequence and after the insertion of trivial cylinders, the components of the limit surface lie on floors. By **`limitHasFloors_of_insertsExist`** it follows from `InsertsExist`, the insertion of one trivial cylinder at a special point, which is the theorem `insertsExist`. So nothing remains to be assumed: `limitHasFloors` and `orderedCompactness` in `SFT.Compactness.CompactnessTheorem` are without this hypothesis.

**The dimension**: `H : StableHamiltonian E Q n` is on a manifold of dimension `2n - 1`, and `2 ≤ n` is assumed; the case of a circle is excluded.

The proof:
* points are added to the surfaces, so that they are stable and the gradients are bounded; the surfaces are then obtained from one nodal surface by plumbing, and the maps converge off the special points (`exists_limitOff_noNeckLoss`); no area is lost in the necks;
* the added points are forgotten (`LimitData.exists_forget'`);
* **`exists_contractedStage`**: components of the limit without area which are not components of the buildings are contracted;
* **`exists_discStage`**: discs at the marked points on which the complex structures do not vary;
* `exists_forms`: near each special point the maps are near a point or near a trivial cylinder, with exponential decay;
* **`limitCyl_and_hasEnd`**: the hypotheses of `FloorsExist` hold; the trivial cylinders of the limit are those of all buildings of the sequence;
* **`exists_limitFloors`**: the limit with its floors is a holomorphic building, and the buildings are obtained from it by plumbing;
* **`exists_limit`**: the composition, and **`orderedCompactness_of_floorsExist`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Orbit SFT.Filler

noncomputable section

namespace SFT.Compactness.Assembly

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [CompactSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {N : ℕ} {H : StableHamiltonian E Q N} {J : H.CompatibleJ}

/-- The Borel sets of a nodal surface. -/
@[reducible] def borelNodal {m : ℕ} (Y : NodalSurface m) : MeasurableSpace Y.S := borel _

theorem borelNodal_spec {m : ℕ} (Y : NodalSurface m) : @BorelSpace Y.S _ (borelNodal Y) := @BorelSpace.mk _ _ (borelNodal Y) rfl

attribute [local instance] borelNodal borelNodal_spec

/-! ## 1. The buildings of the sequence, with ordered points -/

/-- A building on a nodal surface whose marked points are the points of the building, with kinds. -/
structure PointedBuilding (J : H.CompatibleJ) {m : ℕ} (kind : Fin m → Option Bool) where
  Y : NodalSurface m
  B : BuildingData H (NodedSurface.ofNodal Y)
  curve : B.IsCurveBuilding J
  mark_eq : B.mark = {x | ∃ i, kind i = none ∧ Y.marked i = x}
  neg_eq : B.neg = {x | ∃ i, kind i = some false ∧ Y.marked i = x}
  pos_eq : B.pos = {x | ∃ i, kind i = some true ∧ Y.marked i = x}

variable {m : ℕ} {kind : Fin m → Option Bool}

namespace PointedBuilding

/-- The ordered points of the kind `k`. -/
def list (A : PointedBuilding J kind) (k : Option Bool) : List A.Y.S := ((List.finRange m).filter fun i => kind i = k).map A.Y.marked

theorem nodup_list (A : PointedBuilding J kind) (k : Option Bool) : (A.list k).Nodup := ((List.nodup_finRange m).filter _).map A.Y.marked.injective

theorem mem_list (A : PointedBuilding J kind) (k : Option Bool) (x : A.Y.S) : x ∈ A.list k ↔ x ∈ {x | ∃ i, kind i = k ∧ A.Y.marked i = x} := by simp [list]

/-- The building with the order of its points. -/
def ordered (A : PointedBuilding J kind) : OrderedBuilding H J where
  X := NodedSurface.ofNodal A.Y
  B := A.B
  curve := A.curve
  marks := A.list none
  negs := A.list (some false)
  poss := A.list (some true)
  nodup_marks := A.nodup_list _
  nodup_negs := A.nodup_list _
  nodup_poss := A.nodup_list _
  mem_marks x := by rw [A.mark_eq]; exact A.mem_list _ x
  mem_negs x := by rw [A.neg_eq]; exact A.mem_list _ x
  mem_poss x := by rw [A.pos_eq]; exact A.mem_list _ x

/-- The area of the building as a measure. -/
def ν (A : PointedBuilding J kind) : Measure A.Y.S := @BuildingData.areaMeasure _ _ _ _ _ _ _ _ _ H (NodedSurface.ofNodal A.Y) (borelNodal A.Y) A.B

end PointedBuilding

theorem PointedBuilding.ν_singleton (A : PointedBuilding J kind) (y : A.Y.S) : A.ν {y} = 0 := by
  let _ : MeasurableSpace (NodedSurface.ofNodal A.Y).S := borelNodal A.Y
  have _ : BorelSpace (NodedSurface.ofNodal A.Y).S := ⟨rfl⟩
  exact measure_singleton (μ := A.B.areaMeasure) y

theorem PointedBuilding.ν_component (A : PointedBuilding J kind) (hn : 2 ≤ N) (hN : H.IsNondegenerate) (x : A.Y.S) : A.ν (connectedComponent x) = ENNReal.ofReal (A.B.area x) := by
  let _ : MeasurableSpace (NodedSurface.ofNodal A.Y).S := borelNodal A.Y
  have _ : BorelSpace (NodedSurface.ofNodal A.Y).S := ⟨rfl⟩
  have : LocallyConnectedSpace A.Y.S := ChartedSpace.locallyConnectedSpace E2 A.Y.S
  exact A.curve.areaMeasure_clopen hn hN ⟨x⟩ (W := connectedComponent x) isClopen_connectedComponent

/-- A trivial cylinder has area `0`. -/
theorem PointedBuilding.ν_cyl (A : PointedBuilding J kind) (hn : 2 ≤ N) (hN : H.IsNondegenerate) (x : A.Y.S) (hx : A.B.IsVertCyl x) : A.ν (connectedComponent x) = 0 := by
  obtain ⟨δ⟩ := exists_weightSequence J hN
  rw [A.ν_component hn hN, BuildingData.area_eq_zero_of_isTrivialCyl le_rfl (A.curve.isEndMap hn δ) (A.curve.isTrivialCyl_of_isVertCyl hn δ hx), ENNReal.ofReal_zero]

/-- The special points of the surface are those of the building. -/
theorem PointedBuilding.special_eq (A : PointedBuilding J kind) : A.B.special = A.Y.special := by
  ext x
  constructor
  · rintro (((h | h) | h) | h)
    · rw [A.neg_eq] at h; exact Or.inl (h.imp fun i hi => hi.2)
    · rw [A.mark_eq] at h; exact Or.inl (h.imp fun i hi => hi.2)
    · rw [A.pos_eq] at h; exact Or.inl (h.imp fun i hi => hi.2)
    · exact Or.inr h
  · rintro (⟨i, rfl⟩ | h)
    · rcases hk : kind i with _ | _ | _
      · exact Or.inl (Or.inl (Or.inr (A.mark_eq.symm.subset ⟨i, hk, rfl⟩)))
      · exact Or.inl (Or.inl (Or.inl (A.neg_eq.symm.subset ⟨i, hk, rfl⟩)))
      · exact Or.inl (Or.inr (A.pos_eq.symm.subset ⟨i, hk, rfl⟩))
    · exact Or.inr h

/-- **The buildings as a sequence of holomorphic maps**, `HolSeq`, from the surfaces with added points. -/
theorem holSeq_of (hn : 2 ≤ N) (hN : H.IsNondegenerate) {A : ℕ → PointedBuilding J kind} {Λ : ℝ} (hΛ : ∀ i, (A i).B.EnergyLE Λ) {T₀ : ℕ} (hT : ∀ i, (A i).B.top ≤ T₀) :
    HolSeq J (fun n => (A n).Y) (fun n => (A n).B.a) (fun n => (A n).B.u) (fun n => (A n).ν) ((T₀ + 1) * Λ) := by
  have hc : ∀ i, (A i).ordered.IsAdded [] ((A i).ordered.points []).length := fun i => ⟨(A i).Y.connected, List.nodup_nil, fun x hx => by simp at hx, rfl⟩
  have key : ∀ i, HolSeq J (fun _ => (A i).ordered.toNodal (hc i)) (fun _ => (A i).B.a) (fun _ => (A i).B.u) (fun _ => (A i).ordered.areaOn (hc i)) ((T₀ + 1) * Λ) := fun i =>
    holSeq_toNodal hn hN (F := fun _ => (A i).ordered) (fun _ => hΛ i) (fun _ => hT i) (fun _ => hc i)
  have hs : ∀ i, ((A i).ordered.toNodal (hc i)).special ⊆ (A i).Y.special := fun i x hx => by
    rw [← (A i).special_eq]
    exact (((A i).ordered.mem_special_toNodal (hc i)).1 hx).resolve_right List.not_mem_nil
  exact ⟨fun i y hy => (key i).hol 0 y fun h => hy (hs i h), fun i φ hφ B hB hBt hd => (key i).area 0 φ hφ B hB hBt (hd.mono_right (hs i)), fun i φ hφ B hB hBt hd => (key i).energy 0 φ hφ B hB hBt (hd.mono_right (hs i))⟩

/-- The bounds of the theorem. -/
def IsBounded (g : ℤ) (μ : ℕ) (Λ : ℝ) (T : ℕ) (A : ℕ → PointedBuilding J kind) : Prop := ∀ n, (A n).ordered.HasSignature g μ ∧ (A n).B.EnergyLE Λ ∧ (A n).B.top ≤ T

theorem IsBounded.comp {g : ℤ} {μ : ℕ} {Λ : ℝ} {T : ℕ} {A : ℕ → PointedBuilding J kind} (h : IsBounded g μ Λ T A) (κ : ℕ → ℕ) : IsBounded g μ Λ T fun n => A (κ n) := fun n => h (κ n)

/-- **Limit data for a sequence of buildings.** -/
structure LimitStage (A : ℕ → PointedBuilding J kind) where
  D : GluedSeq fun n => (A n).Y
  σ : ℕ → D.X.S → ℝ
  a₀ : D.X.S → ℝ
  u₀ : D.X.S → Q
  lim : LimitData (E := E) D (fun n => (A n).B.a) (fun n => (A n).B.u) (fun n => (A n).ν) σ a₀ u₀

/-- A subsequence. -/
def LimitStage.comp {A : ℕ → PointedBuilding J kind} (S : LimitStage A) {κ : ℕ → ℕ} (hκ : StrictMono κ) : LimitStage fun n => A (κ n) :=
  ⟨S.D.comp hκ, fun n => S.σ (κ n), S.a₀, S.u₀, S.lim.comp hκ⟩

theorem IsBounded.punct {g : ℤ} {μ : ℕ} {Λ : ℝ} {T : ℕ} {A : ℕ → PointedBuilding J kind} (_ : IsBounded g μ Λ T A) (n : ℕ) : ∀ p ∈ (A n).B.punct, p ∈ nodalPts (A n).Y ∨ p ∈ range (A n).Y.marked := by
  rintro p ((h | ⟨z, h⟩) | (h | ⟨z, h⟩))
  · rw [(A n).pos_eq] at h; exact Or.inr (h.imp fun i hi => hi.2)
  · exact Or.inl ⟨_, h.1, Sym2.mem_mk_left _ _⟩
  · rw [(A n).neg_eq] at h; exact Or.inr (h.imp fun i hi => hi.2)
  · exact Or.inl ⟨_, h.1, Sym2.mem_mk_right _ _⟩

/-- The forms at all special points of a limit. -/
structure StageForms {A : ℕ → PointedBuilding J kind} (S : LimitStage A) {N' : ℕ} (Φ : Q → RN N') (rate : EndKind H → ℝ) where
  χ : Fin m → OpenPartialHomeomorph S.D.X.S ℂ
  κ : nodalPts S.D.X → EndKind H
  c₀ : nodalPts S.D.X → ℝ
  m₀ : nodalPts S.D.X → ℝ
  ϑ₀ : nodalPts S.D.X → ℝ
  q₀ : nodalPts S.D.X → Q
  κm : Fin m → EndKind H
  cm : Fin m → ℝ
  mm : Fin m → ℝ
  qm : Fin m → Q
  node : NodeForms S.D (fun n => (A n).B) Φ S.σ S.a₀ S.u₀ rate κ c₀ m₀ ϑ₀ q₀
  mark : MarkedFormsStd S.D (fun n => (A n).B) Φ S.σ S.a₀ S.u₀ rate χ κm cm mm qm
  disc : MarkedDiscs S.D χ

/-! ## 2. The contraction, and the discs at the marked points -/

/-- **The components without area are contracted**, 10.2.2: a component of the limit without area which is unstable is a component of the buildings, a trivial cylinder. -/
theorem exists_contractedStage (hn : 2 ≤ N) (hN : H.IsNondegenerate) {g : ℤ} {μ : ℕ} {Λ : ℝ} {T : ℕ} {A : ℕ → PointedBuilding J kind} (hA : IsBounded g μ Λ T A) (S : LimitStage A) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (S' : LimitStage fun n => A (φ n)), Contracted S'.D (fun n => (A (φ n)).ν) := by
  obtain ⟨φ, hφ, D', σ', a₁, u₁, h1, h2, -⟩ := LimitData.exists_contraction_buildings (Y := fun n => (A n).Y) (B := fun n => (A n).B) hn hN (fun n => (A n).curve) (fun n => (hA n).2.1) (fun n => (A n).special_eq) (fun n => (hA n).1.stable.2)
    (holSeq_of hn hN (fun n => (hA n).2.1) fun n => (hA n).2.2) S.lim
  exact ⟨φ, hφ, ⟨D', σ', a₁, u₁, h1⟩, h2⟩

/-- **Discs at the marked points** on which the complex structures do not vary, for another presentation with the same limit. -/
theorem exists_discStage {A : ℕ → PointedBuilding J kind} (S : LimitStage A) (hc : Contracted S.D (fun n => (A n).ν)) :
    ∃ (φ : ℕ → ℕ) (_ : StrictMono φ) (S' : LimitStage fun n => A (φ n)) (χ : Fin m → OpenPartialHomeomorph S'.D.X.S ℂ), MarkedDiscs S'.D χ ∧ Contracted S'.D (fun n => (A (φ n)).ν) := by
  obtain ⟨N', P, f, χ, h1, h2, h3⟩ := S.lim.exists_markedDiscs fun n y => (A n).ν_singleton y
  exact ⟨fun n => n + N', strictMono_shift N', ⟨P.toGluedSeq, _, _, _, h3⟩, χ, h1, hc.of_adjusted (fun n q hq => (h2.toY n q hq).2) h2.par h2.conv h2.comp⟩

/-! ## 3. The trivial cylinders of the limit -/

/-- The unstable components of the surface are those of the building. -/
theorem PointedBuilding.isUnstable_of (A : PointedBuilding J kind) {x : A.Y.S} (h : A.Y.IsUnstableComponent x) : A.B.IsUnstable x := by
  have hs := A.special_eq
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, (congrArg (fun Z : Set A.Y.S => (Z ∩ connectedComponent x).ncard) hs).trans_le h2⟩
  · exact Or.inr ⟨h1, (congrArg (fun Z : Set A.Y.S => Z ∩ connectedComponent x) hs).trans h2⟩

/-- An unstable component without area is a trivial cylinder. -/
theorem PointedBuilding.isVertCyl_of (A : PointedBuilding J kind) (hn : 2 ≤ N) (hN : H.IsNondegenerate) (hst : ∀ x, A.B.IsConstOn x → ¬ A.B.IsUnstable x) {x : A.Y.S} (h : A.Y.IsUnstableComponent x) (h0 : A.ν (connectedComponent x) = 0) : A.B.IsVertCyl x := by
  let _ : MeasurableSpace (NodedSurface.ofNodal A.Y).S := borelNodal A.Y
  have _ : BorelSpace (NodedSurface.ofNodal A.Y).S := ⟨rfl⟩
  exact (isVertCyl_of_area_eq_zero A.curve hn hN hst (A.isUnstable_of h) h0).1

/-- **The hypotheses for the floors**: a component of the limit which is a trivial cylinder is one of all buildings of the sequence, and no neck ends at it; an unstable component on which the map to `Q` is constant has an end over an orbit. The forms belong to a subsequence. -/
theorem limitCyl_and_hasEnd (hn : 2 ≤ N) (hN : H.IsNondegenerate) {N' : ℕ} {Φ : Q → RN N'} {rate : EndKind H → ℝ} {g : ℤ} {μ : ℕ} {Λ : ℝ} {T : ℕ} {A : ℕ → PointedBuilding J kind} (hA : IsBounded g μ Λ T A) (S : LimitStage A) (hc : Contracted S.D (fun n => (A n).ν)) {φ : ℕ → ℕ} (hφ : StrictMono φ) (Z : StageForms (S.comp hφ) Φ rate) :
    (∀ x ∉ nodalPts S.D.X, IsLimitCyl H S.D.X S.a₀ S.u₀ x → (∀ n, (A n).B.IsVertCyl (S.D.toY n x)) ∧ ∀ y : nodalPts S.D.X, y.1 ∈ connectedComponent x → ∀ n, (S.D.c n).at' y = 0) ∧ UnstableHasEnd S.D.X S.u₀ Z.κ Z.κm := by
  have hH := holSeq_of hn hN (fun n => (hA n).2.1) fun n => (hA n).2.2
  have hd : ∀ p ∉ S.D.X.special, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) S.u₀ p := fun p hp => (S.lim.cylHol_off hH hp).smooth_u.mdifferentiableAt (by simp)
  have hop : IsOpen S.D.X.specialᶜ := (finite_special S.D.X).isClosed.isOpen_compl
  have : LocallyConnectedSpace S.D.X.S := ChartedSpace.locallyConnectedSpace E2 S.D.X.S
  -- where `u₀^*ω = 0` on a component, no area is left
  have hnull : ∀ x, (∀ p ∈ connectedComponent x, p ∉ S.D.X.special → pullOm H.om S.u₀ p = 0) → ∀ p ∈ connectedComponent x, p ∉ S.D.X.special → NullAt S.D (fun n => (A n).ν) p := fun x hx p hp hps => by
    refine S.lim.nullAt_of_vert hH hps ?_
    filter_upwards [hop.mem_nhds hps, isOpen_connectedComponent.mem_nhds hp] with q h1 h2 using hx q h2 h1
  -- the cylinders of `B_n`
  have hcyl : ∀ x, S.D.X.IsUnstableComponent x → (∀ p ∈ connectedComponent x, p ∉ S.D.X.special → pullOm H.om S.u₀ p = 0) → ∀ n, (A n).B.IsVertCyl (S.D.toY n x) := fun x hx h0 n =>
    have h1 := hc.component x hx (hnull x h0) n
    (A n).isVertCyl_of hn hN (hA n).1.stable.2 h1.2.1 h1.2.2.1
  refine ⟨fun x _ hx => ?_, fun x hx ⟨q, hq⟩ => ?_⟩
  · have h0 : ∀ p ∈ connectedComponent x, p ∉ S.D.X.special → pullOm H.om S.u₀ p = 0 := fun p hp hps => hx.pullOm_eq_zero hd hp hps
    have hu : S.D.X.IsUnstableComponent x := by
      obtain ⟨h1, z, z', hz, -⟩ := hx
      refine Or.inl ⟨h1, ?_⟩
      have h2 : S.D.X.special ∩ connectedComponent x = {z, z'} := by rw [← hz, union_comm]; rfl
      rw [h2]; exact (ncard_insert_le _ _).trans (by rw [ncard_singleton])
    exact ⟨hcyl x hu h0, fun y hy => hc.unresolved x hu (hnull x h0) y hy⟩
  · -- a constant map
    have h0 : ∀ p ∈ connectedComponent x, p ∉ S.D.X.special → pullOm H.om S.u₀ p = 0 := fun p hp hps => by
      have h1 : S.u₀ =ᶠ[𝓝 p] fun _ => q := by
        filter_upwards [hop.mem_nhds hps, isOpen_connectedComponent.mem_nhds hp] with y h2 h3 using hq y h3 h2
      exact pullOm_eq_zero (h1.mfderiv_eq.trans mfderiv_const)
    by_contra hcon
    rw [not_or, not_exists, not_exists] at hcon
    simp only [not_and, not_not] at hcon
    -- for large `n` no special point of the component is a puncture
    have e1 : ∀ y : nodalPts S.D.X, ∀ᶠ n in atTop, y.1 ∈ connectedComponent x → S.D.toY (φ n) y.1 ∉ (A (φ n)).B.punct := fun y => by
      by_cases hy : y.1 ∈ connectedComponent x
      · exact (Z.node.node y (fun n => hc.unresolved x hx (hnull x h0) y hy (φ n)) (hcon.1 y hy)).mono fun n hn _ => hn
      · exact Eventually.of_forall fun n h => absurd h hy
    have e2 : ∀ i, ∀ᶠ n in atTop, S.D.X.marked i ∈ connectedComponent x → (A (φ n)).Y.marked i ∉ (A (φ n)).B.punct := fun i => by
      by_cases hi : S.D.X.marked i ∈ connectedComponent x
      · exact (Z.mark.smooth i (hcon.2 i hi)).mono fun n hn _ => hn
      · exact Eventually.of_forall fun n h => absurd h hi
    have : Finite (nodalPts S.D.X) := (finite_nodalPts S.D.X).to_subtype
    obtain ⟨n, h1, h2⟩ := ((eventually_all.2 e1).and (eventually_all.2 e2)).exists
    -- but a trivial cylinder has two punctures
    obtain ⟨-, z, hz, z', -, hzz, -⟩ := hcyl x hx h0 (φ n)
    have hzC : z ∈ (A (φ n)).B.special ∩ connectedComponent (S.D.toY (φ n) x) := by rw [hzz]; exact Or.inl rfl
    obtain ⟨p, hp, hpz⟩ := (hc.component x hx (hnull x h0) (φ n)).1.symm.subset hzC.2
    have hps : p ∈ S.D.X.special := by
      by_contra hps
      have hdom : p ∈ S.D.𝒟.dom (S.D.c (φ n)) := (image_component (P := S.D.presentation) (fun y hy => hc.unresolved x hx (hnull x h0) y hy (φ n))).1 p hp
      have h3 : z ∈ (A (φ n)).Y.special := (A (φ n)).special_eq.subset hzC.1
      rw [← hpz] at h3
      exact toY_notMem_special (P := S.D.presentation) hdom hps h3
    rcases hps with ⟨i, rfl⟩ | hps
    · exact h2 i hp (by rw [← toY_marked S.D (φ n) i, hpz]; exact Or.inl hz)
    · exact h1 ⟨p, hps⟩ hp (by rw [hpz]; exact Or.inl hz)

/-! ## 4. The limit building -/

open Classical in
/-- **The limit**: maps `(a, u)`, the orbits of the forms, the matching `r = expPolar (0, ϑ₀)`. -/
def floorData {A : ℕ → PointedBuilding J kind} (S : LimitStage A) {N' : ℕ} {Φ : Q → RN N'} {rate : EndKind H → ℝ} (Z : StageForms S Φ rate) (top : ℕ) (lev : S.D.X.S → ℕ) (a : S.D.X.S → ℝ) (u : S.D.X.S → Q) : FloorData H (NodedSurface.ofNodal S.D.X) m where
  pt := S.D.X.marked
  kind := kind
  top := top
  floor := lev
  a := a
  u := u
  orbit x := if h : x ∈ nodalPts S.D.X then (Z.κ ⟨x, h⟩).map Prod.fst else if h : x ∈ range S.D.X.marked then (Z.κm h.choose).map Prod.fst else none
  χ := chartAtNode S.D.𝒟
  r := matchAt fun y => Circle.exp (-(2 * Real.pi) * Z.ϑ₀ y)

/-- **The limit is a holomorphic building**, 10.2.3 and 10.2.4: each floor has a component which is not a trivial cylinder, the constant components are stable, and the buildings of the sequence are obtained from the limit by plumbing. -/
theorem exists_limitFloors (hn : 2 ≤ N) {N' : ℕ} {Φ : Q → RN N'} (hΦ : IsProperEmbedding E Φ) {rate : EndKind H → ℝ} (hrate : RateAbove J rate) {A : ℕ → PointedBuilding J kind} (S : LimitStage A) (Z : StageForms S Φ rate) {top : ℕ} {lev : S.D.X.S → ℕ} {g : ℕ → ℕ}
    (hF : IsFloored S.D (fun n => (A n).B) S.σ S.a₀ S.u₀ Z.κ Z.κm top lev g) (hU : UnstableHasEnd S.D.X S.u₀ Z.κ Z.κm) :
    ∃ a u, (floorData S Z top lev a u).IsLimit J ∧ (∀ i ≤ top, ∃ x, lev x = i ∧ ¬ (floorData S Z top lev a u).building.IsVertCyl x) ∧ (∀ x, (floorData S Z top lev a u).building.IsConstOn x → ¬ (floorData S Z top lev a u).building.IsUnstable x) ∧
      ∃ ρ s, PlumbConv S.D (floorData S Z top lev a u).building (fun n => (A n).B) (fun y => Circle.exp (-(2 * Real.pi) * Z.ϑ₀ y)) ρ g s :=
  exists_limitBuilding (kind := kind) hn hΦ hrate (fun i => (A i).curve) (fun i => (A i).neg_eq) (fun i => (A i).mark_eq) (fun i => (A i).pos_eq) S.lim Z.node Z.mark Z.disc hF hU

variable (J) in
/-- **The components of the limit lie on floors**: `FloorsExist J Φ rate` for each proper embedding `Φ` of `Q` and all rates of decay which lie above admissible weights and are the same for both signs of an orbit. This is the hypothesis of this file; it holds by `limitHasFloors`. -/
def _root_.SFT.Compactness.LimitHasFloors : Prop := ∀ {N' : ℕ} {Φ : Q → RN N'} {rate : EndKind H → ℝ}, IsProperEmbedding E Φ → RateAbove J rate → (∀ κ, rate κ.flip = rate κ) → FloorsExist J Φ rate

/-- **The components of the limit lie on floors if a trivial cylinder can be inserted at a special point**: the levels of the components are given by `levelsExist`, the trivial cylinders are translated by `translatesExist`, and cylinders are inserted where a level is jumped over.

The hypothesis `InsertsExist J Φ rate` is proved in `insertsExist`. -/
theorem _root_.SFT.Compactness.limitHasFloors_of_insertsExist (h : ∀ {N' : ℕ} {Φ : Q → RN N'} {rate : EndKind H → ℝ}, IsProperEmbedding E Φ → RateAbove J rate → (∀ κ, rate κ.flip = rate κ) → InsertsExist J Φ rate) : LimitHasFloors J :=
  fun hΦ hr hf => floorsExist_of (levelsExist J _ _) (translatesExist (hr.pos none)) (h hΦ hr hf)

/-- **From limit data to the limit building.** -/
theorem exists_limit (hn : 2 ≤ N) (hN : H.IsNondegenerate) (hfl : LimitHasFloors J) {g : ℤ} {μ : ℕ} {Λ : ℝ} {T : ℕ} {A : ℕ → PointedBuilding J kind} (hA : IsBounded g μ Λ T A) (S : LimitStage A) :
    ∃ κ, StrictMono κ ∧ ∃ F₀ : OrderedBuilding H J, F₀.HasSignature g μ ∧ F₀.LimitOf fun n => (A (κ n)).ordered := by
  -- the embedding and the rates
  obtain ⟨N', Φ, hΦ⟩ := (inferInstance : HasProperEmbedding E Q).exists_emb
  obtain ⟨rate, r₁, -, r₂, h11⟩ := exists_forms J hn hN hΦ Λ
  -- the contraction
  obtain ⟨φ₁, hφ₁, S₁, c₁⟩ := exists_contractedStage hn hN hA S
  -- discs at the marked points
  obtain ⟨φ₂, hφ₂, S₂, χ₂, m₂, c₂⟩ := exists_discStage S₁ c₁
  have g₂ : IsBounded g μ Λ T fun n => A (φ₁ (φ₂ n)) := fun n => hA _
  -- the forms at the special points
  obtain ⟨φ₃, hφ₃, κ, c₀, m₀, ϑ₀, q₀, κm, cm, mm, qm, f₁, f₂⟩ := (h11 S₂.D (fun n => (A (φ₁ (φ₂ n))).B) (fun n => (A _).curve) (fun n => (hA _).2.1) (fun n => g₂.punct n) S₂.lim χ₂).2 m₂
  let Z₃ : StageForms (S₂.comp hφ₃) Φ rate := ⟨χ₂, κ, c₀, m₀, ϑ₀, q₀, κm, cm, mm, qm, f₁, f₂, ⟨m₂.disc, m₂.disjoint, fun i n => m₂.struct i (φ₃ n)⟩⟩
  obtain ⟨k₁, k₂⟩ := limitCyl_and_hasEnd hn hN g₂ S₂ c₂ hφ₃ Z₃
  -- the floors
  obtain ⟨φ₄, hφ₄, D₄, σ₄, a₄, u₄, κ', c', m', ϑ', q', χ', cm', mm', qm', l₄, n₄, k₄, d₄, e₄, top, lev, gg, hF⟩ := hfl hΦ r₁ r₂ (fun n => (A (φ₁ (φ₂ (φ₃ n)))).B) (fun n => (A (φ₁ (φ₂ (φ₃ n)))).ν) (fun n => (A _).curve) (fun n => (A _).ν_singleton) (fun n => (A _).ν_cyl hn hN)
    (fun n => (hA _).1.stable.1) (S₂.D.comp hφ₃) _ _ _ _ _ _ _ _ _ _ _ _ _ (S₂.comp hφ₃).lim f₁ f₂ Z₃.disc (fun x hx hx' => ⟨fun n => (k₁ x hx hx').1 (φ₃ n), fun y hy n => (k₁ x hx hx').2 y hy (φ₃ n)⟩) k₂
  let S₄ : LimitStage fun n => A (φ₁ (φ₂ (φ₃ (φ₄ n)))) := ⟨D₄, σ₄, a₄, u₄, l₄⟩
  let Z₄ : StageForms S₄ Φ rate := ⟨χ', κ', c', m', ϑ', q', κm, cm', mm', qm', n₄, k₄, d₄⟩
  -- the limit building and the convergence
  obtain ⟨a, u, i₁, i₂, i₃, ρ, s, p₁⟩ := exists_limitFloors hn hΦ r₁ S₄ Z₄ hF e₄
  refine ⟨fun n => φ₁ (φ₂ (φ₃ (φ₄ n))), hφ₁.comp (hφ₂.comp (hφ₃.comp hφ₄)), (floorData S₄ Z₄ top lev a u).ordered i₁, i₁.hasSignature i₂ i₃ (genera_of_gluedSeq S₄.D (k := 0) (hA _).1.genus) ?_, p₁.pubLim, p₁.pubLim_marked.mono fun n hn => ?_⟩
  · have h1 : ((A 0).list none).length = μ := (hA 0).1.marked
    rw [← h1, ← FloorData.length_list, FloorData.list, PointedBuilding.list, List.length_map, List.length_map]
    rfl
  · have h2 : ∀ k, (A (φ₁ (φ₂ (φ₃ (φ₄ n))))).list k = ((floorData S₄ Z₄ top lev a u).list k).map (p₁.pubLim.φ n) := fun k => by
      rw [FloorData.list, List.map_map]
      exact List.map_congr_left fun i _ => (hn i).symm
    exact ⟨h2 _, h2 _, h2 _⟩

/-! ## 5. A building with added points -/

/-- The kinds of the points of a building: the marked points, the negative and the positive punctures. -/
def pointKind (μ p q : ℕ) (i : Fin (μ + p + q)) : Option Bool := if i.1 < μ then none else if i.1 < μ + p then some false else some true

theorem kind_lists {α : Type} [DecidableEq α] {l₁ l₂ l₃ T : List α} {μ p q : ℕ} (h : (l₁ ++ l₂ ++ l₃ ++ T).Nodup) (hμ : l₁.length = μ) (hp : l₂.length = p) (hq : l₃.length = q) (f : Fin (μ + p + q) → α)
    (hf : ∀ (i : Fin (μ + p + q)) (hi : i.1 < (l₁ ++ l₂ ++ l₃ ++ T).length), f i = (l₁ ++ l₂ ++ l₃ ++ T)[i.1]) (kd : Fin (μ + p + q) → Option Bool)
    (hk : ∀ i, kd i = if i.1 < μ then none else if i.1 < μ + p then some false else some true) :
    ((List.finRange (μ + p + q)).filter fun i => kd i = none).map f = l₁ ∧ ((List.finRange (μ + p + q)).filter fun i => kd i = some false).map f = l₂ ∧ ((List.finRange (μ + p + q)).filter fun i => kd i = some true).map f = l₃ := by
  subst hμ hp hq
  have hlen : ∀ i : Fin (l₁.length + l₂.length + l₃.length), i.1 < (l₁ ++ l₂ ++ l₃ ++ T).length := fun i => by simp only [List.length_append]; omega
  have hmap : (List.finRange (l₁.length + l₂.length + l₃.length)).map f = l₁ ++ l₂ ++ l₃ := by
    refine List.ext_getElem (by simp [Nat.add_assoc]) fun i h1 h2 => ?_
    rw [List.getElem_map, hf _ (hlen _)]
    simp only [List.getElem_finRange, Fin.val_cast]
    exact List.getElem_append_left h2
  have h' := h.of_append_left
  have d3 := List.disjoint_of_nodup_append h'
  have d2 := List.disjoint_of_nodup_append h'.of_append_left
  have key : ∀ i, (kd i = none → f i ∈ l₁) ∧ (kd i = some false → f i ∈ l₂) ∧ (kd i = some true → f i ∈ l₃) := fun i => by
    rw [hk, hf i (hlen i)]
    by_cases h1 : i.1 < l₁.length
    · simp only [if_pos h1, forall_const, reduceCtorEq, false_imp_iff, and_true]
      rw [List.getElem_append_left (by simp only [List.length_append]; omega), List.getElem_append_left (by simp only [List.length_append]; omega), List.getElem_append_left h1]
      exact List.getElem_mem _
    · by_cases h2 : i.1 < l₁.length + l₂.length
      · simp only [if_neg h1, if_pos h2, forall_const, reduceCtorEq, false_imp_iff, and_true, true_and, Option.some.injEq, Bool.false_eq_true]
        rw [List.getElem_append_left (by simp only [List.length_append]; omega), List.getElem_append_left (by simp only [List.length_append]; omega), List.getElem_append_right (by omega)]
        exact List.getElem_mem _
      · simp only [if_neg h1, if_neg h2, forall_const, reduceCtorEq, false_imp_iff, true_and, Option.some.injEq, Bool.true_eq_false]
        rw [List.getElem_append_left (by simp only [List.length_append]; omega), List.getElem_append_right (by simp only [List.length_append]; omega)]
        exact List.getElem_mem _
  have hfil : ∀ (k : Option Bool) (l : List α), (∀ i, kd i = k ↔ f i ∈ l) → ((List.finRange (l₁.length + l₂.length + l₃.length)).filter fun i => kd i = k).map f = (l₁ ++ l₂ ++ l₃).filter fun x => x ∈ l := fun k l hl => by
    rw [← hmap, List.filter_map]
    congr 1
    refine List.filter_congr fun i _ => ?_
    simp only [Function.comp, hl]
  have nn : ∀ (l l' : List α), l.Disjoint l' → l.filter (fun x => x ∈ l') = [] := fun l l' hd => List.filter_eq_nil_iff.2 fun x hx => by simpa using hd hx
  have ss : ∀ l : List α, l.filter (fun x => x ∈ l) = l := fun l => List.filter_eq_self.2 fun x hx => by simpa using hx
  have d13 : l₁.Disjoint l₃ := fun x h1 h2 => d3 (List.mem_append_left _ h1) h2
  have d23 : l₂.Disjoint l₃ := fun x h1 h2 => d3 (List.mem_append_right _ h1) h2
  have cases : ∀ i, kd i = none ∨ kd i = some false ∨ kd i = some true := fun i => by rcases kd i with _ | _ | _ <;> simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hfil none l₁ fun i => ⟨(key i).1, fun h1 => ?_⟩, List.filter_append, List.filter_append, ss, nn _ _ d2.symm, nn _ _ d13.symm, List.append_nil, List.append_nil]
    rcases cases i with h2 | h2 | h2
    exacts [h2, (d2 h1 ((key i).2.1 h2)).elim, (d13 h1 ((key i).2.2 h2)).elim]
  · rw [hfil (some false) l₂ fun i => ⟨(key i).2.1, fun h1 => ?_⟩, List.filter_append, List.filter_append, ss, nn _ _ d2, nn _ _ d23.symm, List.append_nil, List.nil_append]
    rcases cases i with h2 | h2 | h2
    exacts [(d2 ((key i).1 h2) h1).elim, h2, (d23 h1 ((key i).2.2 h2)).elim]
  · rw [hfil (some true) l₃ fun i => ⟨(key i).2.2, fun h1 => ?_⟩, List.filter_append, List.filter_append, ss, nn _ _ d13, nn _ _ d23, List.nil_append, List.nil_append]
    rcases cases i with h2 | h2 | h2
    exacts [(d13 ((key i).1 h2) h1).elim, (d23 ((key i).2.1 h2) h1).elim, h2]

section PointedOf

variable (F : OrderedBuilding H J) {μ p q M : ℕ} {T : List F.X.S}

open Classical in
theorem list_eq (hT : F.IsAdded T M) (hμ : F.marks.length = μ) (hp : F.negs.length = p) (hq : F.poss.length = q) (hM : μ + p + q ≤ M) (k : Option Bool) :
    ((List.finRange (μ + p + q)).filter fun i => pointKind μ p q i = k).map (fun i => (F.toNodal hT).marked (Fin.castLEEmb hM i)) = match k with | none => F.marks | some false => F.negs | some true => F.poss := by
  have h := kind_lists (T := T) hT.nodup_points hμ hp hq (fun i => (F.toNodal hT).marked (Fin.castLEEmb hM i)) (fun i hi => rfl) (pointKind μ p q) fun i => rfl
  rcases k with _ | _ | _
  exacts [h.1, h.2.1, h.2.2]

theorem mem_kind (hT : F.IsAdded T M) (hμ : F.marks.length = μ) (hp : F.negs.length = p) (hq : F.poss.length = q) (hM : μ + p + q ≤ M) (k : Option Bool) (x : F.X.S) :
    (x ∈ match k with | none => F.marks | some false => F.negs | some true => F.poss) ↔ ∃ i, pointKind μ p q i = k ∧ (F.toNodal hT).marked (Fin.castLEEmb hM i) = x := by
  have h := list_eq F hT hμ hp hq hM k
  have h1 : (x ∈ match k with | none => F.marks | some false => F.negs | some true => F.poss) ↔ x ∈ ((List.finRange (μ + p + q)).filter fun i => pointKind μ p q i = k).map (fun i => (F.toNodal hT).marked (Fin.castLEEmb hM i)) := by
    exact iff_of_eq (congrArg (fun l : List F.X.S => x ∈ l) h.symm)
  refine h1.trans ?_
  refine List.mem_map.trans (exists_congr fun i => and_congr_left fun _ => ?_)
  simp

/-- **A building with ordered points as `PointedBuilding`**, on the surface with the added points forgotten. -/
def pointedOf (hT : F.IsAdded T M) (hμ : F.marks.length = μ) (hp : F.negs.length = p) (hq : F.poss.length = q) (hM : μ + p + q ≤ M) : PointedBuilding J (pointKind μ p q) where
  Y := NodalSurface.keepMarks (F.toNodal hT) (Fin.castLEEmb hM)
  B := F.B
  curve := F.curve
  mark_eq := Set.ext fun x => (F.mem_marks x).symm.trans (mem_kind F hT hμ hp hq hM none x)
  neg_eq := Set.ext fun x => (F.mem_negs x).symm.trans (mem_kind F hT hμ hp hq hM (some false) x)
  pos_eq := Set.ext fun x => (F.mem_poss x).symm.trans (mem_kind F hT hμ hp hq hM (some true) x)

theorem ordered_pointedOf (hT : F.IsAdded T M) (hμ : F.marks.length = μ) (hp : F.negs.length = p) (hq : F.poss.length = q) (hM : μ + p + q ≤ M) : (pointedOf F hT hμ hp hq hM).ordered = F := by
  have h1 : (pointedOf F hT hμ hp hq hM).list none = F.marks := list_eq F hT hμ hp hq hM none
  have h2 : (pointedOf F hT hμ hp hq hM).list (some false) = F.negs := list_eq F hT hμ hp hq hM (some false)
  have h3 : (pointedOf F hT hμ hp hq hM).list (some true) = F.poss := list_eq F hT hμ hp hq hM (some true)
  have key : ∀ G : OrderedBuilding H J, ∀ (m₁ m₂ m₃ : List G.X.S) (e₁ e₂ e₃ e₄ e₅ e₆) (_ : m₁ = G.marks) (_ : m₂ = G.negs) (_ : m₃ = G.poss), (⟨G.X, G.B, G.curve, m₁, m₂, m₃, e₁, e₂, e₃, e₄, e₅, e₆⟩ : OrderedBuilding H J) = G := by
    rintro G _ _ _ _ _ _ _ _ _ rfl rfl rfl; rfl
  exact key F _ _ _ _ _ _ _ _ _ h1 h2 h3

end PointedOf

/-! ## 6. The theorem -/

/-- **The compactness theorem for ordered buildings from the existence of floors**, BEHWZ, Theorem 10.1. The manifold has dimension `2n - 1` with `2 ≤ n`.

The hypothesis `LimitHasFloors J` is proved in `limitHasFloors`, and `orderedCompactness` is the theorem without it. The bound for the height, which is a hypothesis in `OrderedCompactness J`, follows from the bound for the energy, `exists_top_bound`. -/
theorem _root_.SFT.orderedCompactness_of_floorsExist (hn : 2 ≤ N) (hfl : LimitHasFloors J) : OrderedCompactness J := by
  intro hN g μ Λ F hF ⟨T₀, hT₀⟩
  obtain ⟨κ, hκ, M, p, q, T, hT, D, σ, a₀, u₀, fl, orb, l₁, l₂, l₃⟩ := exists_limitOff_noNeckLoss J hn hN g μ Λ F hF
  have hμ : ∀ n, (F (κ n)).marks.length = μ := fun n => (hF _).1.marked
  have hM : μ + p + q ≤ M := by
    have h1 := (hT 0).length
    simp only [OrderedBuilding.points, List.length_append, hμ, (l₂ 0).1, (l₂ 0).2] at h1
    omega
  let A : ℕ → PointedBuilding J (pointKind μ p q) := fun n => pointedOf (F (κ n)) (hT n) (hμ n) (l₂ n).1 (l₂ n).2 hM
  have hAF : ∀ n, (A n).ordered = F (κ n) := fun n => ordered_pointedOf _ _ _ _ _ _
  have hA : IsBounded g μ Λ T₀ A := fun n => ⟨by rw [hAF]; exact (hF _).1, (hF _).2, hT₀ _⟩
  have hν : ∀ n y, (A n).ν {y} = 0 := fun n y => (A n).ν_singleton y
  -- the added points are forgotten
  have hhol : HolSeq J (fun n => (A n).Y) (fun n => (A n).B.a) (fun n => (A n).B.u) (fun n => (A n).ν) ((T₀ + 1) * Λ) := holSeq_of hn hN (fun n => (hF _).2) fun n => hT₀ _
  have l₄ : LimitData (E := E) D (fun n => (F (κ n)).B.a) (fun n => (F (κ n)).B.u) (fun n => (F (κ n)).areaOn (hT n)) σ a₀ u₀ :=
    ⟨l₁.shift, fun p h1 h2 => l₁.conv_a p (by rintro (h | h); exacts [h2 h, h1 h]), fun p h1 h2 => l₁.conv_u p (by rintro (h | h); exacts [h2 h, h1 h]), l₃⟩
  obtain ⟨a₁, u₁, -, l₅⟩ := l₄.exists_forget' (J := J) hν (Fin.castLEEmb hM) (Λ := (T₀ + 1) * Λ) fun i hi => (hhol.exists_on (D.forget (Fin.castLEEmb hM)).presentation (p := D.X.marked i) (by
    rintro (⟨j, hj⟩ | h)
    exacts [hi ⟨j, D.X.marked.injective hj⟩, D.X.marked_not_nodal i _ h.choose_spec.1 h.choose_spec.2])).imp fun W hW => ⟨hW.1, hW.2.hol, hW.2.area, hW.2.energy⟩
  obtain ⟨κ', hκ', F₀, h1, h2⟩ := exists_limit hn hN hfl hA ⟨D.forget (Fin.castLEEmb hM), σ, a₁, u₁, l₅⟩
  refine ⟨fun n => κ (κ' n), hκ.comp hκ', F₀, h1, ?_⟩
  simpa only [hAF] using h2

end SFT.Compactness.Assembly
