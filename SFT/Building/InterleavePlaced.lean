import SFT.Building.InterleaveInsertPieces
import SFT.Perturbation.PieceLimitsAssembly

/-!
# Buildings with given parts and columns

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4.

* `IsPlaced B y f col W ε U`: the building `B` consists of the parts `W_c` and of the columns `U_s`. If the floors of `W_c` which consist of trivial cylinders are left out, the result is `y_c`, and its floor `j` is the floor `f_c(j)` of `B`. A column has one trivial cylinder on every floor, over the orbit `col s`.
* `IsPlaced.pull`: the same on an isomorphic surface.
* **`exists_placed`**: for a distribution `T` of the floors of the `y_c` there is such a building, on a finite union of connected surfaces, with holomorphic trivial cylinders; every piece of it is a piece of some `y_c`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open NodedSurface CylEnd BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {k : ℕ} {δ₀ : OrbitsStar H → ℝ} {K S : Type}

/-- **The building `B` consists of parts and of columns.** -/
structure IsPlaced {X : NodedSurface} (B : BuildingData H X) (y : K → Building H k δ₀) (f : K → ℕ → ℕ) (col : S → orbits H) (W : K → Set X.S) (ε : ∀ c, (y c).dom.S → X.S) (U : S → Set X.S) : Prop where
  range c : B.IsRange (W c) 0 B.top
  drop c : IsDrop B (W c) B.top (y c).data (ε c)
  floor c x : B.floor (ε c x) = f c ((y c).data.floor x)
  mono c i j : i < j → j ≤ (y c).data.top → f c i < f c j
  disj c c' : c ≠ c' → Disjoint (W c) (W c')
  col_range s : B.IsRange (U s) 0 B.top
  col_trivial s : ∀ x ∈ U s, B.IsTrivialCyl x
  col_neg s : ∃ q ∈ U s, q ∈ B.neg ∧ B.orbit q = some (col s) ∧ ∀ q' ∈ U s, q' ∈ B.negAll → B.floor q' = 0 → q' = q
  col_disj s s' : s ≠ s' → Disjoint (U s) (U s')
  col_part s c : Disjoint (U s) (W c)
  cover x : (∃ c, x ∈ W c) ∨ ∃ s, x ∈ U s

/-- The same on an isomorphic surface. -/
theorem IsPlaced.pull {X X' : NodedSurface} {B : BuildingData H X} {y : K → Building H k δ₀} {f : K → ℕ → ℕ} {col : S → orbits H} {W : K → Set X.S} {ε : ∀ c, (y c).dom.S → X.S} {U : S → Set X.S} (h : IsPlaced B y f col W ε U) (e : X'.Iso X) :
    IsPlaced (B.pull e) y f col (fun c => e.φ ⁻¹' W c) (fun c x => e.φ.symm (ε c x)) fun s => e.φ ⁻¹' U s where
  range c := isRange_pull e (h.range c)
  drop c := (h.drop c).pullBase e
  floor c x := by
    change B.floor (e.φ (e.φ.symm (ε c x))) = _
    rw [e.φ.apply_symm_apply]; exact h.floor c x
  mono := h.mono
  disj c c' hc := (h.disj c c' hc).preimage _
  col_range s := isRange_pull e (h.col_range s)
  col_trivial s x hx := (isTrivialCyl_pull B e x).2 (h.col_trivial s _ hx)
  col_neg s := by
    obtain ⟨q, h1, h2, h3, h4⟩ := h.col_neg s
    refine ⟨e.φ.symm q, ?_, ?_, ?_, fun q' a1 a2 a3 => ?_⟩
    · change e.φ (e.φ.symm q) ∈ U s; rwa [e.φ.apply_symm_apply]
    · change e.φ (e.φ.symm q) ∈ B.neg; rwa [e.φ.apply_symm_apply]
    · change B.orbit (e.φ (e.φ.symm q)) = _; rwa [e.φ.apply_symm_apply]
    · rw [negAll_pull] at a2
      rw [← h4 _ a1 a2 a3, e.φ.symm_apply_apply]
  col_disj s s' hs := (h.col_disj s s' hs).preimage _
  col_part s c := (h.col_part s c).preimage _
  cover x := h.cover (e.φ x)

namespace Pattern

variable {y : K → Building H k δ₀} [Finite K] [Finite S] (T : Pattern y S)

/-- **The column `s`.** -/
def Wcol (s : S) : Set T.dom.S := ⋃ p : {p : T.Cyl // p.1.1 = .inr (.inr s)}, range (T.cp p.1)

variable {T}

theorem cp_mem_Wcol {s : S} {p : T.Cyl} {w : CylEnd.Sp.S} : (T.cp p w : T.dom.S) ∈ T.Wcol s ↔ p.1.1 = .inr (.inr s) := by
  constructor
  · intro h
    obtain ⟨p', w', h⟩ := mem_iUnion.1 h
    rw [← T.cp_fst h]; exact p'.2
  · exact fun h => mem_iUnion.2 ⟨⟨p, h⟩, w, rfl⟩

theorem mem_Wcol {s : S} {x : T.dom.S} : x ∈ T.Wcol s ↔ ∃ p w, p.1.1 = .inr (.inr s) ∧ x = T.cp p w := by
  constructor
  · intro h
    obtain ⟨p, w, h⟩ := mem_iUnion.1 h
    exact ⟨p.1, w, p.2, h.symm⟩
  · rintro ⟨p, w, h, rfl⟩; exact cp_mem_Wcol.2 h

theorem pt_notMem_Wcol {s : S} {c : K} {w : (y c).dom.S} : (T.pt c w : T.dom.S) ∉ T.Wcol s := fun h => by
  obtain ⟨p, w', -, e⟩ := mem_Wcol.1 h
  exact T.pt_ne_cp e

theorem Low.mem_Wcol {s : T.Str} {i : ℕ} {x : T.dom.S} (h : T.Low s i x) (t : S) : x ∈ T.Wcol t ↔ s = .inr (.inr t) := by
  rcases h with ⟨h, rfl⟩ | ⟨c', z, rfl, rfl, rfl⟩
  · exact cp_mem_Wcol
  · exact iff_of_false pt_notMem_Wcol (by simp)

theorem Upp.mem_Wcol {s : T.Str} {i : ℕ} {x : T.dom.S} (h : T.Upp s i x) (t : S) : x ∈ T.Wcol t ↔ s = .inr (.inr t) := by
  rcases h with ⟨h, rfl⟩ | ⟨c', z, q, h1, rfl, rfl, rfl⟩ | ⟨c', q, rfl, rfl, rfl⟩
  · exact cp_mem_Wcol
  · exact iff_of_false pt_notMem_Wcol (by simp)
  · exact iff_of_false pt_notMem_Wcol (by simp)

theorem Link.mem_Wcol {x x' : T.dom.S} (h : T.Link x x') (t : S) : x ∈ T.Wcol t ↔ x' ∈ T.Wcol t := by
  obtain ⟨s, i, h1, h2⟩ := h
  exact (h1.mem_Wcol t).trans (h2.mem_Wcol t).symm

variable {A : T.Str → ℕ → T.Pt → T.Pt → Set (E2 × E2)}

/-- **A column consists of the floors `0, …, M`.** -/
theorem isRange_Wcol (t : S) : (T.data A).IsRange (T.Wcol t) 0 T.M where
  clopen := isClopen_iUnion_of_finite fun p => (T.isEmb_cp p.1).isClopen_range
  node x x' h hx := by
    obtain ⟨c', w, w', -, rfl, rfl⟩ := isNode_iff.1 h
    exact (pt_notMem_Wcol hx).elim
  floor_ge _ _ := Nat.zero_le _
  floor_le x _ := T.fl_le x
  neg z hz h h1 := by
    rcases h with h | ⟨w, h⟩
    · exact h.1
    · exact (h1 w h (((isIface_iff.1 h).mem_Wcol t).2 hz)).elim
  pos z hz h h1 := by
    rcases h with h | ⟨w, h⟩
    · exact h.1
    · exact (h1 w h (((isIface_iff.1 h).mem_Wcol t).1 hz)).elim

/-- **The parts and the columns of the new building.** -/
theorem Consts.isPlaced {ch : T.dom.S → OpenPartialHomeomorph T.dom.S ℂ} {κ : T.Str → ℕ → ℂ} (h : T.Consts ch κ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ₀ o) :
    IsPlaced (T.data (T.angles ch κ)) y T.f T.col T.W T.pt T.Wcol where
  range c := isRange_W c
  drop c := h.isDrop hk hδ c
  floor _ _ := rfl
  mono := T.mono
  disj c c' := disjoint_W
  col_range := isRange_Wcol
  col_trivial s x hx := by
    obtain ⟨p, w, -, rfl⟩ := mem_Wcol.1 hx
    exact isTrivialCyl_cp hk hδ p w
  col_neg s := by
    let p : T.Cyl := ⟨(.inr (.inr s), 0), Nat.zero_le _, Nat.succ_pos _⟩
    have hU : T.Upp (.inr (.inr s)) 0 (T.cp p pI) := Or.inl ⟨p.2, rfl⟩
    have hn : (T.cp p pI : T.dom.S) ∈ (T.data (T.angles ch κ)).negAll := mem_negAll.2 ⟨_, _, hU⟩
    refine ⟨T.cp p pI, cp_mem_Wcol.2 rfl, ?_, ?_, fun q' h1 h2 h3 => ?_⟩
    · rcases hn with hn | ⟨w, hw⟩
      · exact hn
      · exact absurd hw.2 (Nat.succ_ne_zero _).symm
    · rw [hU.orbit_eq, T.orb_col]
    · obtain ⟨s', i, h4⟩ := mem_negAll.1 h2
      obtain rfl := (h4.mem_Wcol s).1 h1
      obtain rfl : i = 0 := h4.fl_eq.symm.trans h3
      exact h4.unique hU
  col_disj s s' hs := disjoint_left.2 fun x h1 h2 => by
    obtain ⟨p, w, h3, rfl⟩ := mem_Wcol.1 h1
    have h4 := h3.symm.trans (cp_mem_Wcol.1 h2)
    exact hs (Sum.inr_injective (Sum.inr_injective h4))
  col_part s c := disjoint_left.2 fun x h1 h2 => by
    obtain ⟨p, w, h3, rfl⟩ := mem_Wcol.1 h1
    have h4 := cp_mem_W.1 h2
    rw [h3] at h4; exact h4
  cover x := by
    rcases T.pt_cases x with ⟨c, w, rfl⟩ | ⟨p, w, rfl⟩
    · exact Or.inl ⟨c, pt_mem_W.2 rfl⟩
    · obtain ⟨⟨s, i⟩, hp⟩ := p
      match s, hp with
      | .inl z, hp => exact Or.inl ⟨z.1, cp_mem_W.2 rfl⟩
      | .inr (.inl q), hp => exact Or.inl ⟨q.1, cp_mem_W.2 rfl⟩
      | .inr (.inr s), hp => exact Or.inr ⟨s, cp_mem_Wcol.2 rfl⟩

end Pattern

/-- **The building for a given distribution of the floors, on a union of connected surfaces.** -/
theorem exists_placed [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J} [Finite K] [Finite S] {y : K → Building H 3 (δ.δ 0).δ} (hy : ∀ c, (y c).CylHolomorphic) (T : Pattern y S) :
    ∃ (I : Type) (_ : Fintype I) (Y : I → NodalSurface 0) (B : BuildingData H (NodedSurface.sigma Y)) (hB : B.IsBuilding 3 (δ.δ 0).δ) (W : K → Set (NodedSurface.sigma Y).S) (ε : ∀ c, (y c).dom.S → (NodedSurface.sigma Y).S) (U : S → Set (NodedSurface.sigma Y).S),
      B.top = T.M ∧ (bld hB).CylHolomorphic ∧ IsPlaced B y T.f T.col W ε U ∧ ∀ b : (bld hB).floorPieces, ∃ (c : K) (b' : (y c).floorPieces), buildingClass δ ((bld hB).piece b) = buildingClass δ ((y c).piece b') := by
  obtain ⟨ch, κ, h⟩ := T.exists_consts (δ.δ 0).pos le_rfl (δ.δ 0).lt
  obtain ⟨I, hI, Y, ⟨e⟩⟩ := NodedSurface.exists_iso_sigma (X := (Pattern.limit h).dom)
  let _ := Fintype.ofFinite I
  have hB := (Pattern.limit h).isBuilding.pull e le_rfl (δ.δ 0).pos
  have Φ : Building.Iso (bld hB) (Pattern.limit h) := Building.Iso.ofRel e (.refl _)
  refine ⟨I, inferInstance, Y, (Pattern.limit h).data.pull e, hB, _, _, _, rfl, ?_, (h.isPlaced le_rfl (δ.δ 0).pos).pull e, fun b => ?_⟩
  · exact (Pattern.cylHolomorphic h hy).iso Φ.symm
  · obtain ⟨κ', -, h2⟩ := Building.exists_piecesEquiv Φ
    obtain ⟨g, -⟩ := h2 b
    obtain ⟨c, b', Ψ, -⟩ := Pattern.exists_piece h (κ' b)
    exact ⟨c, b', buildingClass_eq.2 ⟨g.trans Ψ.symm⟩⟩

end SFT
