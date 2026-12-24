import SFT.Building.TrivialCylinder
import SFT.Building.VisiblePoints

/-!
# Automorphisms of stable buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §3.3: the category of stable buildings is groupoidal, that is, all
morphisms are isomorphisms, and between two objects there are finitely many of them.

* `BuildingData.IsSym B f`: the automorphism `f` of the surface preserves the special points, the positive and the negative punctures, and `u`.
* **`IsBuilding.finite_sym`**: on every component a set of such automorphisms which preserve the component has finitely many restrictions,
  provided that they also preserve `a` if the component is a trivial cylinder. For components which are stable with their special points this
  is the classical theorem; if `A(C) > 0`, three finite fibres of `u` are added to the special points, see `VisiblePoints.lean`; for
  trivial cylinders see `TrivialCylinder.lean`.
* **`Building.Iso.shift_eq_zero`**, `Building.Iso.comm_a_self`: the shifts of an automorphism of a building vanish: `(a, u) ∘ φ = (a, u)`. This
  uses that every floor has a component which is not a trivial cylinder.
* **`Building.finite_hom`**: **the sets of morphisms are finite**; together with `Building.groupoid` this is the statement above.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}

/-! ## 0. Iterates -/

namespace NodedSurface.Iso

variable {X : NodedSurface}

/-- The iterates of an automorphism. -/
def iter (f : X.Iso X) : ℕ → X.Iso X
  | 0 => refl X
  | m + 1 => (iter f m).trans f

theorem iter_apply (f : X.Iso X) (m : ℕ) (x : X.S) : (f.iter m).φ x = f.φ^[m] x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iterate_succ_apply', ← ih]; rfl

/-- A power of an automorphism preserves a given component. -/
theorem exists_iter_mem (f : X.Iso X) (x : X.S) : ∃ m, 0 < m ∧ (f.iter m).φ x ∈ connectedComponent x := by
  have : Finite (ConnectedComponents X.S) := inferInstance
  obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite fun m : ℕ => ConnectedComponents.mk ((f.iter m).φ x)
  have key : ∀ i j : ℕ, i < j → ConnectedComponents.mk ((f.iter i).φ x) = ConnectedComponents.mk ((f.iter j).φ x) →
      ∃ m, 0 < m ∧ (f.iter m).φ x ∈ connectedComponent x := fun i j hij h => by
    refine ⟨j - i, Nat.sub_pos_of_lt hij, ?_⟩
    rw [← preimage_connectedComponent (f.iter i), mem_preimage]
    have h1 : (f.iter i).φ ((f.iter (j - i)).φ x) = (f.iter j).φ x := by
      rw [iter_apply, iter_apply, iter_apply, ← iterate_add_apply, Nat.add_sub_cancel' hij.le]
    rw [h1]
    exact ConnectedComponents.coe_eq_coe'.1 h.symm
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact key i j h1 h
  · exact key j i h1 h.symm

end NodedSurface.Iso

/-! ## 1. Symmetries of the data on one component -/

namespace BuildingData

variable {H : StableHamiltonian E Q n} {X : NodedSurface} {B : BuildingData H X} {k : ℕ} {δ : OrbitsStar H → ℝ}

variable (B) in
/-- `f` preserves the special points, the positive and the negative punctures, and `u` off the punctures. -/
structure IsSym (f : X.Iso X) : Prop where
  special : ∀ y, f.φ y ∈ B.special ↔ y ∈ B.special
  posAll : ∀ y, f.φ y ∈ B.posAll ↔ y ∈ B.posAll
  negAll : ∀ y, f.φ y ∈ B.negAll ↔ y ∈ B.negAll
  comm_u : ∀ y, y ∉ B.punct → B.u (f.φ y) = B.u y

theorem IsSym.punct {f : X.Iso X} (h : B.IsSym f) (y : X.S) : f.φ y ∈ B.punct ↔ y ∈ B.punct := or_congr (h.posAll y) (h.negAll y)

theorem IsSym.refl : B.IsSym (NodedSurface.Iso.refl X) := ⟨fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ _ => rfl⟩

theorem IsSym.trans {f g : X.Iso X} (hf : B.IsSym f) (hg : B.IsSym g) : B.IsSym (f.trans g) where
  special y := (hg.special _).trans (hf.special y)
  posAll y := (hg.posAll _).trans (hf.posAll y)
  negAll y := (hg.negAll _).trans (hf.negAll y)
  comm_u y hy := (hg.comm_u _ fun h => hy ((hf.punct y).1 h)).trans (hf.comm_u y hy)

theorem IsSym.iter {f : X.Iso X} (hf : B.IsSym f) (m : ℕ) : B.IsSym (f.iter m) := by
  induction m with
  | zero => exact IsSym.refl
  | succ m ih => exact ih.trans hf

/-- **Finiteness of the symmetries on one component of a building.** -/
theorem IsBuilding.finite_sym [T2Space Q] (h : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 ≤ δ o)
    (hδ' : ∀ o, δ o < 2 * Real.pi) (x : X.S) {A : Set (X.Iso X)} (hA : ∀ f ∈ A, B.IsSym f)
    (hC : ∀ f ∈ A, f.φ x ∈ connectedComponent x)
    (ha : B.IsTrivialCyl x → ∀ f ∈ A, ∀ y ∈ connectedComponent x, y ∉ B.punct → B.a (f.φ y) = B.a y) :
    ((fun f : X.Iso X => (connectedComponent x).domRestrict f.φ) '' A).Finite := by
  classical
  by_cases hx : B.IsTrivialCyl x
  · obtain ⟨P, -, h1, -⟩ := h.finite_trivialCyl hk hδ hδ' hx hC (fun f hf y hy => ((hA f hf).posAll y).2 hy)
      (fun f hf y hy => ((hA f hf).negAll y).2 hy) fun f hf y hyC hy => ⟨ha hx f hf y hyC hy, (hA f hf).comm_u y hy⟩
    exact h1
  -- a finite set of points, invariant and sufficient for stability
  obtain ⟨P, hP, hst, hPA⟩ : ∃ P : Set X.S, P.Finite ∧ ¬ X.IsUnstableFor P x ∧ ∀ f ∈ A, ∀ y ∈ P, f.φ y ∈ P := by
    by_cases hu : B.IsUnstable x
    · obtain ⟨U, hU, ⟨z, hz⟩, hUz⟩ := h.exists_visible hk (h.stable x hx hu)
      have hfib : ∀ Z : Set Q, Z.Finite → ∃ y ∈ connectedComponent x, y ∉ B.special ∧ B.u y ∉ Z ∧
          {y' | y' ∉ B.punct ∧ B.u y' = B.u y}.Finite := fun Z hZ => by
        obtain ⟨y, hyU, hys, hyZ, -, -, hyf⟩ :=
          h.exists_finite_fibre hk hδ (hUz z hz).2.1 (hUz z hz).2.2.1.injective (hU.mem_nhds hz) hZ
        exact ⟨y, (hUz y hyU).1, hys, hyZ, hyf⟩
      obtain ⟨y₁, h1C, h1s, -, h1f⟩ := hfib ∅ finite_empty
      obtain ⟨y₂, h2C, h2s, h2Z, h2f⟩ := hfib {B.u y₁} (finite_singleton _)
      obtain ⟨y₃, h3C, h3s, h3Z, h3f⟩ := hfib {B.u y₁, B.u y₂} (toFinite _)
      set P : Set X.S := {y' | y' ∉ B.punct ∧ B.u y' = B.u y₁} ∪ {y' | y' ∉ B.punct ∧ B.u y' = B.u y₂} ∪
        {y' | y' ∉ B.punct ∧ B.u y' = B.u y₃} with hPdef
      have hPf : P.Finite := (h1f.union h2f).union h3f
      have hns : ∀ y, y ∉ B.special → y ∉ B.punct := fun y hy hp => hy (punct_subset_special hp)
      have h12 : y₁ ≠ y₂ := fun e => h2Z (by rw [e]; rfl)
      have h13 : y₁ ≠ y₃ := fun e => h3Z (by rw [e]; exact Or.inl rfl)
      have h23 : y₂ ≠ y₃ := fun e => h3Z (by rw [e]; exact Or.inr rfl)
      refine ⟨P, hPf, NodedSurface.not_isUnstableFor ((two_lt_ncard_iff (hPf.subset inter_subset_left)).2 ⟨y₁, y₂, y₃,
        ⟨Or.inl (Or.inl ⟨hns _ h1s, rfl⟩), h1C⟩, ⟨Or.inl (Or.inr ⟨hns _ h2s, rfl⟩), h2C⟩, ⟨Or.inr ⟨hns _ h3s, rfl⟩, h3C⟩,
        h12, h13, h23⟩), fun f hf y hy => ?_⟩
      have key : ∀ q, y ∈ {y' | y' ∉ B.punct ∧ B.u y' = q} → f.φ y ∈ {y' | y' ∉ B.punct ∧ B.u y' = q} := fun q hq =>
        ⟨fun hp => hq.1 (((hA f hf).punct y).1 hp), ((hA f hf).comm_u y hq.1).trans hq.2⟩
      exact hy.imp (Or.imp (key _) (key _)) (key _)
    · exact ⟨B.special, h.finite_special, hu, fun f hf y hy => ((hA f hf).special y).2 hy⟩
  refine (NodedSurface.finite_restr hP hst (fun f : A => f.1) (fun f => hC f.1 f.2) fun f y hy => hPA f.1 f.2 y hy.1).subset ?_
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨⟨f, hf⟩, rfl⟩

end BuildingData

/-! ## 2. Automorphisms of a building -/

namespace Building

variable {H : StableHamiltonian E Q n} {k : ℕ} {δ : OrbitsStar H → ℝ} {α β : Building H k δ}

theorem Iso.isSym (f : Iso α α) : α.data.IsSym f.φ where
  special y := by
    have h := f.rel.special
    rw [BuildingData.special_pull] at h
    exact Set.ext_iff.1 h y
  posAll y := by
    have h := f.rel.posAll
    rw [BuildingData.posAll_pull] at h
    exact Set.ext_iff.1 h y
  negAll y := by
    have h := f.rel.negAll
    rw [BuildingData.negAll_pull] at h
    exact Set.ext_iff.1 h y
  comm_u := f.comm_u

/-- **The shifts of an automorphism vanish.** -/
theorem Iso.shift_eq_zero [T2Space Q] (f : Iso α α) (hk : 3 ≤ k) (hδ : ∀ o, 0 ≤ δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) {c : ℕ → ℝ}
    (hc : ∀ x, x ∉ α.data.punct → α.data.a (f.φ.φ x) = α.data.a x + c (α.data.floor x)) {i : ℕ} (hi : i ≤ α.data.top) :
    c i = 0 := by
  obtain ⟨x₀, hx₀, hnt⟩ := α.isBuilding.nontrivial i hi
  -- a point of the component which is not a puncture
  obtain ⟨x, hx, hxp⟩ : ∃ x ∈ connectedComponent x₀, x ∉ α.data.punct := by
    have : Nonempty α.dom.S := ⟨x₀⟩
    by_contra hcon
    push Not at hcon
    have h1 := α.isBuilding.eventually_punct x₀
    have h2 : (𝓝[≠] x₀).NeBot := by
      obtain ⟨φ, hφ⟩ := α.dom.exists_isHolChart x₀
      obtain ⟨s, hs⟩ := hφ.exists_polar_mem (U := {x₀}ᶜ) self_mem_nhdsWithin
      by_contra hne
      rw [not_neBot] at hne
      obtain ⟨s', hs'⟩ := hφ.exists_polar_mem (U := ∅) (by rw [hne]; exact mem_bot)
      exact (hs' (s', 0) le_rfl).2
    obtain ⟨y, hy1, hy2⟩ := (h1.and (nhdsWithin_le_nhds (isOpen_connectedComponent.mem_nhds mem_connectedComponent))).exists
    exact hy1.1 (hcon y hy2)
  have hCx : connectedComponent x₀ = connectedComponent x := connectedComponent_eq hx
  have hfl : ∀ y ∈ connectedComponent x₀, α.data.floor y = i := fun y hy => by
    rw [← hx₀]
    exact α.isBuilding.floor_const.apply_eq_of_isPreconnected isPreconnected_connectedComponent hy mem_connectedComponent
  have hfloor : ∀ (m : ℕ) (y : α.dom.S), α.data.floor ((f.φ.iter m).φ y) = α.data.floor y := fun m y => by
    induction m with
    | zero => rfl
    | succ m ih => exact (f.floor _).trans ih
  have hshift : ∀ m : ℕ, α.data.a ((f.φ.iter m).φ x) = α.data.a x + m * c i := fun m => by
    induction m with
    | zero => rw [Nat.cast_zero, zero_mul, add_zero]; rfl
    | succ m ih =>
      have h1 : (f.φ.iter m).φ x ∉ α.data.punct := fun h => hxp (((f.isSym.iter m).punct x).1 h)
      refine (hc _ h1).trans ?_
      rw [ih, hfloor, hfl x hx]; push_cast; ring
  obtain ⟨m, hm, hmC⟩ := f.φ.exists_iter_mem x₀
  have hmul : ∀ j : ℕ, (f.φ.iter (m * j)).φ x₀ ∈ connectedComponent x₀ := fun j => by
    induction j with
    | zero => exact mem_connectedComponent
    | succ j ih =>
      have h1 : (f.φ.iter (m * (j + 1))).φ x₀ = (f.φ.iter m).φ ((f.φ.iter (m * j)).φ x₀) := by
        rw [NodedSurface.Iso.iter_apply, NodedSurface.Iso.iter_apply, NodedSurface.Iso.iter_apply, ← iterate_add_apply]
        congr 2; ring
      rw [h1]
      rw [← preimage_connectedComponent (f.φ.iter m), mem_preimage, ← connectedComponent_eq hmC] at ih
      exact ih
  have hfin := α.isBuilding.finite_sym hk hδ hδ' x₀ (A := range fun j : ℕ => f.φ.iter (m * j))
    (by rintro _ ⟨j, rfl⟩; exact f.isSym.iter _) (by rintro _ ⟨j, rfl⟩; exact hmul j) fun h => absurd h hnt
  rw [← range_comp] at hfin
  obtain ⟨j, j', hjj, he⟩ : ∃ j j' : ℕ, j ≠ j' ∧ (connectedComponent x₀).domRestrict (f.φ.iter (m * j)).φ =
      (connectedComponent x₀).domRestrict (f.φ.iter (m * j')).φ := by
    by_contra hcon
    push Not at hcon
    exact infinite_range_of_injective (fun j j' h => by by_contra h1; exact hcon j j' h1 h) hfin
  have h1 := congrArg α.data.a (congrFun he ⟨x, hx⟩)
  have h2 : α.data.a x + (m * j : ℕ) * c i = α.data.a x + (m * j' : ℕ) * c i := by rw [← hshift, ← hshift]; exact h1
  have h3 : ((m * j : ℕ) - (m * j' : ℕ) : ℝ) * c i = 0 := by linarith
  refine (mul_eq_zero.1 h3).resolve_left fun h4 => hjj ?_
  have h5 : m * j = m * j' := by exact_mod_cast sub_eq_zero.1 h4
  exact Nat.eq_of_mul_eq_mul_left hm h5

/-- **Automorphisms preserve the map `(a, u)`**, not only up to shifts. -/
theorem Iso.comm_a_self [T2Space Q] (f : Iso α α) (hk : 3 ≤ k) (hδ : ∀ o, 0 ≤ δ o) (hδ' : ∀ o, δ o < 2 * Real.pi)
    {x : α.dom.S} (hx : x ∉ α.data.punct) : α.data.a (f.φ.φ x) = α.data.a x := by
  obtain ⟨c, hc⟩ := f.comm_a
  rw [hc x hx, f.shift_eq_zero hk hδ hδ' hc (α.isBuilding.floor_le x), add_zero]

/-- **The automorphism groups are finite.** -/
theorem finite_aut [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 ≤ δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) (α : Building H k δ) :
    Finite (Iso α α) := by
  have h1 : (range fun f : Iso α α => f.φ).Finite := by
    refine NodedSurface.finite_of_restr ?_ fun p => ?_
    · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
      exact ⟨g.trans f.symm, rfl⟩
    · refine α.isBuilding.finite_sym hk hδ hδ' p ?_ (fun f hf => hf.2) ?_
      · rintro _ ⟨⟨f, rfl⟩, -⟩; exact f.isSym
      · rintro - _ ⟨⟨f, rfl⟩, -⟩ y - hy
        exact f.comm_a_self hk hδ hδ' hy
  have := h1.to_subtype
  exact Finite.of_injective_finite_range (f := fun f : Iso α α => f.φ) fun f g h => Iso.ext h

/-- **The category of stable buildings is groupoidal**: there are only finitely many morphisms between two objects; all of them are
isomorphisms by `Building.groupoid`. -/
theorem finite_hom [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 ≤ δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) (α β : Building H k δ) :
    Finite (α ⟶ β) := by
  rcases isEmpty_or_nonempty (Iso α β) with h | ⟨⟨f₀⟩⟩
  · exact (inferInstance : Finite (Iso α β))
  · have := finite_aut hk hδ hδ' α
    refine Finite.of_injective (β := Iso α α) (fun g : Iso α β => g.trans f₀.symm) fun g g' h => ?_
    refine Iso.ext (NodedSurface.Iso.ext fun x => ?_)
    have h1 : f₀.φ.symm.φ (g.φ.φ x) = f₀.φ.symm.φ (g'.φ.φ x) := congrArg (fun k : Iso α α => k.φ.φ x) h
    exact f₀.φ.symm.injective h1

end Building

end SFT
