import GWMemoir.General.SymplecticPoints
import GWMemoir.General.UnorderedMarkedPoints

/-!
# Stabilizations of stable maps

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §3.1, Definition 3.1 and Lemma 3.2 (pp. 61–62), for an arbitrary stable map
`α = (S, j, M, D, u)` of class `(k, δ)`, `k ≥ 3`: any noded Riemann surface as domain, any
symplectic manifold `(Q, ω)` (Hausdorff, without boundary) as target.

## Main results

* `stableMapIsoGroup`: the automorphism group `G = Aut(α)`.
* `IsPartialStabilization α A`: the clauses (1), (2), (4), (5), (6) of Definition 3.1;
  **`IsStabilization α A`**: Definition 3.1, with clause (3) read by components
  (`HasStableComponents`).
* `IsStabilization.finite_markedAut`: the automorphism group `G*` of `(S, j, M ∪ Σ, D)`, `M ∪ Σ`
  unordered, is finite; `IsStabilization.toMarkedAut`, `toMarkedAut_injective`: `G ⊆ G*`.
* **`exists_stabilization`** (Lemma 3.2): a stable map with finite automorphism group has a
  stabilization.
* **`finite_automorphisms`**: the automorphism group of a stable map is finite, given the
  classical finiteness theorem for stable noded Riemann surfaces
  (`FiniteAutOfStableComponents`); `finiteIsos_of_classical`: the finiteness of the sets of
  isomorphisms between stable maps, `FiniteIsos'`.
* **`exists_stabilization_of_classical`**: Lemma 3.2 with the classical theorem as only
  hypothesis.

For the finiteness of `Aut(α)` one marks, on every unstable component, points `z` such that `Tu` is
injective along the whole fibre of `u` through `z` (`exists_regular_near`); these fibres are finite
and invariant under `Aut(α)`, so `Aut(α)` is a subgroup of the finite automorphism group of the
surface with these unordered marked points.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {δ : ℝ}

/-! ## 1. The automorphism group of a stable map -/

/-- The automorphism group `G` of the stable map `α`, `g * h = g ∘ h`. -/
instance stableMapIsoGroup (α : StableMap om m k δ) : Group (StableMap.Iso α α) where
  mul f g := g.trans f
  one := StableMap.Iso.refl α
  inv f := f.symm
  mul_assoc _ _ _ := StableMap.Iso.ext fun _ => rfl
  one_mul _ := StableMap.Iso.ext fun _ => rfl
  mul_one _ := StableMap.Iso.ext fun _ => rfl
  inv_mul_cancel f := StableMap.Iso.ext fun x => f.φ.symm_apply_apply x

section Aut

variable {α : StableMap om m k δ}

theorem aut_mul_apply (f g : StableMap.Iso α α) (x : α.dom.S) :
    (f * g).φ.φ x = f.φ.φ (g.φ.φ x) := rfl

theorem aut_one_apply (x : α.dom.S) : (1 : StableMap.Iso α α).φ.φ x = x := rfl

theorem aut_inv_apply_self (f : StableMap.Iso α α) (x : α.dom.S) : f⁻¹.φ.φ (f.φ.φ x) = x :=
  f.φ.symm_apply_apply x

theorem aut_apply_inv_self (f : StableMap.Iso α α) (x : α.dom.S) : f.φ.φ (f⁻¹.φ.φ x) = x :=
  f.φ.apply_symm_apply x

/-- Isomorphisms of noded surfaces map nodal points to nodal points. -/
theorem iso_mem_nodalPts {X Y : NodalSurface m} (f : X.Iso Y) {x : X.S} (hx : x ∈ X.nodalPts) :
    f.φ x ∈ Y.nodalPts := by
  obtain ⟨p, hp, hxp⟩ := hx
  exact ⟨Sym2.map f.φ p, f.nodes ▸ mem_image_of_mem _ hp, Sym2.mem_map.2 ⟨x, hxp, rfl⟩⟩

theorem iso_mem_special {X Y : NodalSurface m} (f : X.Iso Y) {x : X.S} (hx : x ∈ X.special) :
    f.φ x ∈ Y.special := by
  rcases hx with ⟨i, rfl⟩ | hx
  · exact Or.inl ⟨i, (f.marked i).symm⟩
  · exact Or.inr (iso_mem_nodalPts f hx)

/-- Automorphisms preserve the complement of the special points. -/
theorem aut_notMem_special (g : StableMap.Iso α α) {x : α.dom.S} (hx : x ∉ α.dom.special) :
    g.φ.φ x ∉ α.dom.special := fun h => hx (by
  have := iso_mem_special g⁻¹.φ h
  rwa [aut_inv_apply_self] at this)

/-- The condition of Definition 3.1 (6) is invariant under the automorphisms of `α`. -/
theorem aut_isSymplecticAt (hk : 3 ≤ k) (g : StableMap.Iso α α) {z : α.dom.S}
    (hz : z ∉ α.dom.special) (h : IsSymplecticAt om α.dom α.u z) :
    IsSymplecticAt om α.dom α.u (g.φ.φ z) :=
  h.map g.φ.φ (fun _ v => g.φ.holo_apply rfl v) g.comm
    ((StableMap.contMDiffAt hk α fun hn => aut_notMem_special g hz (Or.inr hn)).mdifferentiableAt
      one_ne_zero)

/-- The automorphisms of `α`, as automorphisms of `(S, j, D)`. -/
def autToUnmarked (α : StableMap om m k δ) :
    StableMap.Iso α α →* α.dom.unmarked.Iso α.dom.unmarked where
  toFun g := ⟨g.φ.φ, g.φ.holo, fun i => i.elim0, g.φ.nodes⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem autMap_autToUnmarked (g : StableMap.Iso α α) (x : α.dom.S) :
    autMap (autToUnmarked α g) x = g.φ.φ x := rfl

theorem autToUnmarked_injective : Injective (autToUnmarked α) := fun f g hfg =>
  StableMap.Iso.ext fun x => by rw [← autMap_autToUnmarked, hfg, autMap_autToUnmarked]

/-- An `Aut(α)`-invariant set together with the marked points is preserved by `Aut(α)`. -/
theorem autToUnmarked_mem {A : Set α.dom.S} (hA : ∀ (g : StableMap.Iso α α), ∀ z ∈ A, g.φ.φ z ∈ A)
    (g : StableMap.Iso α α) :
    autToUnmarked α g ∈ markedAut α.dom (range α.dom.marked ∪ A) := by
  have hsub : ∀ g : StableMap.Iso α α, ∀ x ∈ range α.dom.marked ∪ A,
      g.φ.φ x ∈ range α.dom.marked ∪ A := by
    rintro g _ (⟨i, rfl⟩ | hx)
    · exact Or.inl ⟨i, (g.φ.marked i).symm⟩
    · exact Or.inr (hA g _ hx)
  refine mem_markedAut.2 (Subset.antisymm ?_ fun x hx => ?_)
  · rintro _ ⟨x, hx, rfl⟩
    exact hsub g x hx
  · exact ⟨g⁻¹.φ.φ x, hsub g⁻¹ x hx, aut_apply_inv_self g x⟩

end Aut

/-! ## 2. Memoir Definition 3.1 -/

/-- The clauses (1), (2), (4), (5), (6) of **Memoir Definition 3.1**. -/
structure IsPartialStabilization (α : StableMap om m k δ) (A : Set α.dom.S) : Prop where
  finite : A.Finite
  /-- (1) `Σ` lies in the complement of `M ∪ |D|`. -/
  disjoint_special : Disjoint A α.dom.special
  /-- (2) every automorphism of `α` maps `Σ` onto itself. -/
  invariant : ∀ g : StableMap.Iso α α, g.φ.φ '' A = A
  /-- (4) points of `Σ` with the same image lie in one orbit of `Aut(α)`. -/
  one_orbit : ∀ z ∈ A, ∀ z' ∈ A, α.u z = α.u z' → ∃ g : StableMap.Iso α α, g.φ.φ z = z'
  /-- (5) `u(Σ)` does not meet `u(|D| ∪ M)`. -/
  disjoint_image : Disjoint (α.u '' A) (α.u '' α.dom.special)
  /-- (6) at the points of `Σ`, `Tu` is injective and `u*ω` is non-degenerate with the orientation
  of `j`. -/
  symplectic : ∀ z ∈ A, IsSymplecticAt om α.dom α.u z

/-- **Memoir Definition 3.1**: a stabilization of the stable map `α = (S, j, M, D, u)`.  Clause (3),
the stability of `(S, j, M ∪ Σ, D)`, `M ∪ Σ` unordered, is read by components. -/
structure IsStabilization (α : StableMap om m k δ) (A : Set α.dom.S) : Prop
    extends IsPartialStabilization α A where
  /-- (3) `(S, j, M ∪ Σ, D)` is stable. -/
  stable : HasStableComponents α.dom (range α.dom.marked ∪ A)

namespace IsPartialStabilization

variable {α : StableMap om m k δ} {A : Set α.dom.S}

theorem apply_mem (h : IsPartialStabilization α A) (g : StableMap.Iso α α) {z : α.dom.S}
    (hz : z ∈ A) : g.φ.φ z ∈ A :=
  (h.invariant g).subset (mem_image_of_mem _ hz)

theorem notMem_special (h : IsPartialStabilization α A) {z : α.dom.S} (hz : z ∈ A) :
    z ∉ α.dom.special := disjoint_left.1 h.disjoint_special hz

theorem notMem_nodalPts (h : IsPartialStabilization α A) {z : α.dom.S} (hz : z ∈ A) :
    z ∉ α.dom.nodalPts := fun hn => h.notMem_special hz (Or.inr hn)

/-- `M ∪ Σ` lies off the nodal points. -/
theorem disjoint_nodalPts (h : IsPartialStabilization α A) :
    Disjoint (range α.dom.marked ∪ A) α.dom.nodalPts := by
  refine disjoint_left.2 ?_
  rintro _ (⟨i, rfl⟩ | hx) hn
  · exact α.dom.marked_notMem_nodalPts i hn
  · exact h.notMem_nodalPts hx hn

/-- The points of `Σ` over a point of `Q` form one orbit. -/
theorem fibre_eq_orbit (h : IsPartialStabilization α A) {z : α.dom.S} (hz : z ∈ A) :
    {z' ∈ A | α.u z' = α.u z} = range fun g : StableMap.Iso α α => g.φ.φ z := by
  ext z'
  constructor
  · rintro ⟨hz', he⟩
    exact h.one_orbit z hz z' hz' he.symm
  · rintro ⟨g, rfl⟩
    exact ⟨h.apply_mem g hz, g.comm z⟩

/-- The inclusion `G ⊆ G*` of the automorphisms of `α` in those of `(S, j, M ∪ Σ, D)`, with
`M ∪ Σ` unordered. -/
def toMarkedAut (h : IsPartialStabilization α A) :
    StableMap.Iso α α →* markedAut α.dom (range α.dom.marked ∪ A) :=
  (autToUnmarked α).codRestrict _ (autToUnmarked_mem fun g _ hz => h.apply_mem g hz)

theorem toMarkedAut_apply (h : IsPartialStabilization α A) (g : StableMap.Iso α α)
    (x : α.dom.S) : autMap (h.toMarkedAut g).1 x = g.φ.φ x := rfl

/-- **`G ⊆ G*`** (Memoir, p. 62). -/
theorem toMarkedAut_injective (h : IsPartialStabilization α A) : Injective h.toMarkedAut :=
  fun _ _ hfg => autToUnmarked_injective (congrArg Subtype.val hfg)

end IsPartialStabilization

/-- **`G*` is finite** (Memoir, p. 62), by the classical theorem. -/
theorem IsStabilization.finite_markedAut {α : StableMap om m k δ} {A : Set α.dom.S}
    (hcl : FiniteAutOfStableComponents) (h : IsStabilization α A) :
    Finite (markedAut α.dom (range α.dom.marked ∪ A)) :=
  General.finite_markedAut hcl α.dom ((finite_range _).union h.finite) h.disjoint_nodalPts h.stable

/-! ## 3. Memoir Lemma 3.2 -/

/-- The empty set satisfies the clauses (1), (2), (4), (5), (6). -/
theorem isPartialStabilization_empty (α : StableMap om m k δ) : IsPartialStabilization α ∅ where
  finite := finite_empty
  disjoint_special := empty_disjoint _
  invariant _ := image_empty _
  one_orbit _ hz := absurd hz (notMem_empty _)
  disjoint_image := by rw [image_empty]; exact empty_disjoint _
  symplectic _ hz := absurd hz (notMem_empty _)

/-- If no component of `(S, j, M, D)` is unstable, the empty set is a stabilization. -/
theorem isStabilization_empty {α : StableMap om m k δ} (h : ∀ x, ¬ α.dom.IsUnstableComponent x) :
    IsStabilization α ∅ where
  toIsPartialStabilization := isPartialStabilization_empty α
  stable x hx := h x (by rwa [union_empty] at hx)

/-- On a component which is unstable for `M ∪ A` the area is positive, so there is a point off the
special points, near which `u` is `C¹`, with `Tu` injective and `u*ω` positive. -/
theorem exists_symplectic_point_of_unstable (α : StableMap om m k δ) {A : Set α.dom.S}
    (hA : A.Finite) {x : α.dom.S} (hx : IsUnstableWith α.dom (range α.dom.marked ∪ A) x) :
    ∃ z ∈ connectedComponent x, z ∉ α.dom.special ∧ IsSymplecticAt om α.dom α.u z :=
  exists_symplectic_point (α.stable x (hx.anti subset_union_left ((finite_range _).union hA)))
    α.dom.special_finite

/-- **One step of the proof of Memoir Lemma 3.2**: if the component `C` through `x` is unstable for
`M ∪ A`, one can add to `A` the orbit of a point of `C`. -/
theorem IsPartialStabilization.exists_step (hk : 3 ≤ k) {α : StableMap om m k δ}
    [Finite (StableMap.Iso α α)] {A : Set α.dom.S} (h : IsPartialStabilization α A) {x : α.dom.S}
    (hx : IsUnstableWith α.dom (range α.dom.marked ∪ A) x) :
    ∃ A', IsPartialStabilization α A' ∧ A ⊆ A' ∧
      ∃ z ∈ A', z ∈ connectedComponent x ∧ z ∉ range α.dom.marked ∪ A ∪ α.dom.nodalPts := by
  have hloc : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
  obtain ⟨z₀, hz₀C, hz₀s, hz₀⟩ := exists_symplectic_point_of_unstable α h.finite hx
  have hC1 := StableMap.contMDiffAt hk α fun hn => hz₀s (Or.inr hn)
  -- move the point slightly
  obtain ⟨z, ⟨hzC, hzω⟩, hzu⟩ := exists_near_value_notMem hC1 hz₀.1
    (inter_mem (isOpen_connectedComponent.mem_nhds hz₀C) (eventually_isSymplecticAt hC1 hz₀))
    (Z := α.u '' (α.dom.special ∪ A)) ((α.dom.special_finite.union h.finite).image _)
  have hzs : z ∉ α.dom.special := fun hh => hzu (mem_image_of_mem _ (Or.inl hh))
  have hzA : z ∉ A := fun hh => hzu (mem_image_of_mem _ (Or.inr hh))
  set O : Set α.dom.S := range fun g : StableMap.Iso α α => g.φ.φ z with hO
  have hzO : z ∈ O := ⟨1, rfl⟩
  have huO : ∀ y ∈ O, α.u y = α.u z := by
    rintro _ ⟨g, rfl⟩
    exact g.comm z
  have hgO : ∀ g : StableMap.Iso α α, ∀ y ∈ O, g.φ.φ y ∈ O := by
    rintro g _ ⟨g', rfl⟩
    exact ⟨g * g', rfl⟩
  have hmem : ∀ g : StableMap.Iso α α, ∀ y ∈ A ∪ O, g.φ.φ y ∈ A ∪ O := by
    rintro g y (hy | hy)
    · exact Or.inl (h.apply_mem g hy)
    · exact Or.inr (hgO g y hy)
  refine ⟨A ∪ O, ⟨h.finite.union (finite_range _), ?_, fun g => ?_, ?_, ?_, ?_⟩, subset_union_left,
    z, Or.inr hzO, hzC, ?_⟩
  · refine disjoint_left.2 ?_
    rintro y (hy | ⟨g, rfl⟩)
    · exact h.notMem_special hy
    · exact aut_notMem_special g hzs
  · refine Subset.antisymm (image_subset_iff.2 (hmem g)) fun y hy => ?_
    exact ⟨g⁻¹.φ.φ y, hmem g⁻¹ y hy, aut_apply_inv_self g y⟩
  · rintro y (hy | hy) y' (hy' | hy') he
    · exact h.one_orbit y hy y' hy' he
    · exact absurd ⟨y, Or.inr hy, he.trans (huO y' hy')⟩ hzu
    · exact absurd ⟨y', Or.inr hy', he.symm.trans (huO y hy)⟩ hzu
    · obtain ⟨g, rfl⟩ := hy
      obtain ⟨g', rfl⟩ := hy'
      exact ⟨g' * g⁻¹, congrArg g'.φ.φ (aut_inv_apply_self g z)⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨y, hy | hy, rfl⟩ hs
    · exact disjoint_left.1 h.disjoint_image (mem_image_of_mem _ hy) hs
    · rw [huO y hy] at hs
      exact hzu (image_mono subset_union_left hs)
  · rintro y (hy | ⟨g, rfl⟩)
    · exact h.symplectic y hy
    · exact aut_isSymplecticAt hk g hzs hzω
  · rintro ((hh | hh) | hh)
    · exact hzs (Or.inl hh)
    · exact hzA hh
    · exact hzs (Or.inr hh)

/-- **Memoir Lemma 3.2**: every stable map `α = (S, j, M, D, u)` of class `(k, δ)`, `k ≥ 3`, with
finite automorphism group has a stabilization. -/
theorem exists_stabilization (hk : 3 ≤ k) (α : StableMap om m k δ)
    [Finite (StableMap.Iso α α)] : ∃ A, IsStabilization α A := by
  obtain ⟨A, hA, hst⟩ := exists_hasStableComponents α.dom (finite_range α.dom.marked)
    (Good := IsPartialStabilization α) (fun _ h => h.finite) (isPartialStabilization_empty α)
    fun A hA x hx => hA.exists_step hk hx
  exact ⟨A, { hA with stable := hst }⟩

/-! ## 4. The automorphism group of a stable map is finite -/

/-- Finitely many fibres of `u`, off the special points, meet the unstable components often
enough: a finite `Aut(α)`-invariant set for which all components are stable. -/
theorem exists_invariant_hasStableComponents [T2Space Q] (hk : 3 ≤ k) (α : StableMap om m k δ) :
    ∃ A : Set α.dom.S, A.Finite ∧ Disjoint A α.dom.special ∧
      (∀ g : StableMap.Iso α α, ∀ z ∈ A, g.φ.φ z ∈ A) ∧
      HasStableComponents α.dom (range α.dom.marked ∪ A) := by
  have hloc : LocallyConnectedSpace α.dom.S := ChartedSpace.locallyConnectedSpace E2 α.dom.S
  suffices h : ∃ A : Set α.dom.S, (A.Finite ∧ Disjoint A α.dom.special ∧
      ∀ g : StableMap.Iso α α, ∀ z ∈ A, g.φ.φ z ∈ A) ∧
      HasStableComponents α.dom (range α.dom.marked ∪ A) by
    obtain ⟨A, ⟨h1, h2, h3⟩, h4⟩ := h
    exact ⟨A, h1, h2, h3, h4⟩
  refine exists_hasStableComponents α.dom (finite_range α.dom.marked)
    (Good := fun A => A.Finite ∧ Disjoint A α.dom.special ∧
      ∀ g : StableMap.Iso α α, ∀ z ∈ A, g.φ.φ z ∈ A) (fun _ h => h.1)
    (A₀ := ∅) ⟨finite_empty, empty_disjoint _, fun _ _ hz => absurd hz (notMem_empty _)⟩ ?_
  rintro A ⟨hAf, hAs, hAg⟩ x hx
  obtain ⟨z₀, hz₀C, hz₀s, hz₀⟩ := exists_symplectic_point_of_unstable α hAf hx
  obtain ⟨z, hzC, hzu, hreg⟩ := exists_regular_near α.dom.finite_nodalPts
    (fun y hy => StableMap.contMDiffAt hk α hy) (fun hn => hz₀s (Or.inr hn)) hz₀.1
    (isOpen_connectedComponent.mem_nhds hz₀C)
    (Z := α.u '' (α.dom.special ∪ A)) ((α.dom.special_finite.union hAf).image _)
  have hzu' : ∀ y, α.u y = α.u z → y ∉ α.dom.special ∪ A := fun y hy hh =>
    hzu (Or.inl ⟨y, hh, hy⟩)
  have hfib : {y | α.u y = α.u z}.Finite := finite_fibre α.continuous fun y hy =>
    ⟨StableMap.contMDiffAt hk α fun hn => hzu' y hy (Or.inl (Or.inr hn)), hreg y hy⟩
  refine ⟨A ∪ {y | α.u y = α.u z}, ⟨hAf.union hfib, ?_, ?_⟩, subset_union_left, z, Or.inr rfl, hzC,
    ?_⟩
  · exact disjoint_union_left.2 ⟨hAs, disjoint_left.2 fun y hy hs => hzu' y hy (Or.inl hs)⟩
  · rintro g y (hy | hy)
    · exact Or.inl (hAg g y hy)
    · exact Or.inr ((g.comm y).trans hy)
  · rintro ((hh | hh) | hh)
    · exact hzu' z rfl (Or.inl (Or.inl hh))
    · exact hzu' z rfl (Or.inr hh)
    · exact hzu' z rfl (Or.inl (Or.inr hh))

/-- **The automorphism group `G` of a stable map is finite** (Memoir, p. 61: a consequence of the
stability condition), given the classical finiteness theorem for noded Riemann surfaces. -/
theorem finite_automorphisms [T2Space Q] (hcl : FiniteAutOfStableComponents) (hk : 3 ≤ k)
    (α : StableMap om m k δ) : Finite (StableMap.Iso α α) := by
  obtain ⟨A, h1, h2, h3, h4⟩ := exists_invariant_hasStableComponents hk α
  have hd : Disjoint (range α.dom.marked ∪ A) α.dom.nodalPts := by
    refine disjoint_left.2 ?_
    rintro _ (⟨i, rfl⟩ | hx) hn
    · exact α.dom.marked_notMem_nodalPts i hn
    · exact disjoint_left.1 h2 hx (Or.inr hn)
  have := finite_markedAut hcl α.dom ((finite_range _).union h1) hd h4
  exact Finite.of_injective ((autToUnmarked α).codRestrict _ (autToUnmarked_mem h3))
    fun _ _ hfg => autToUnmarked_injective (congrArg Subtype.val hfg)

/-- The sets of isomorphisms between stable maps are finite (`FiniteIsos'`, and `FiniteIsos` for
`k = 3`), given the classical theorem. -/
theorem finiteIsos_of_classical [T2Space Q] (hcl : FiniteAutOfStableComponents) (hk : 3 ≤ k) :
    FiniteIsos' (om := om) m k δ := fun α β => by
  have := finite_automorphisms hcl hk α
  rcases isEmpty_or_nonempty (StableMap.Iso α β) with h | ⟨⟨f₀⟩⟩
  · infer_instance
  · refine Finite.of_injective (fun f : StableMap.Iso α β => f.trans f₀.symm) fun f g hfg => ?_
    have h1 := congrArg (fun q : StableMap.Iso α α => q.trans f₀) hfg
    simpa only [StableMap.Iso.trans_assoc, StableMap.Iso.symm_trans, StableMap.Iso.trans_refl]
      using h1

/-- **Memoir Lemma 3.2** for every stable map, with the classical finiteness theorem as only
hypothesis. -/
theorem exists_stabilization_of_classical [T2Space Q] (hcl : FiniteAutOfStableComponents)
    (hk : 3 ≤ k) (α : StableMap om m k δ) : ∃ A, IsStabilization α A :=
  have := finite_automorphisms hcl hk α
  exists_stabilization hk α

end GWMemoir.General
