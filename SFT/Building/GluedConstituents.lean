import SFT.Building.GluedFloors
import SFT.Building.ComponentSurface
import GWMemoir.General.GenusOneAbelian
import GWMemoir.General.GenusInvariance
import GWMemoir.General.ArithmeticGenus

/-!
# The constituents of an unstable component of a glued surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, Definition 3.1 (2) and §8.3: the condition `2g + # ≥ 3` for the
components of a glued building. Let `C` be a component of a glued surface. Its constituents are the components of `S` from which it is
glued; the special points are the points of a finite set `P` and the nodal points.

* **`constituents_of_unstable`**: if `C` is not stable, and every constituent is stable or a sphere with two special points, then all
  constituents are spheres with two special points. (`2g - 2 + #` is additive under gluing. Here only this consequence is needed: a sphere
  is glued from `n` spheres at `n - 1` nodal pairs; a torus without special points is the whole glued surface.)
* **`MultiDisks.constituents_of_unstable`**: the same for `MultiDisks.glued`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.General.SmallDiskStructure

noncomputable section

namespace SFT

/-! ## 1. One nodal surface -/

section One

variable {X : NodalSurface 0} {𝒟 : SmallDiskStructure X} {c : PlumbingPar X} {k : AlmostComplexStructure E2 X.S} (hk : 𝒟.AgreesOn k)
  {P : Set X.S}

/-- The special points which are not glued are mapped injectively to the special points of the glued surface. -/
theorem ncard_unglued_le (hPf : P.Finite) (hPd : P ⊆ 𝒟.dom c)
    (hPi : ∀ p ∈ P, ∀ q ∈ 𝒟.dom c, 𝒟.proj c p = 𝒟.proj c q → p = q) (ζ : 𝒟.Glued c) :
    {p ∈ (P ∪ X.nodalPts) ∩ 𝒟.part c ζ | ∀ y : nodalPts X, y.1 = p → c.at' y = 0}.ncard ≤
      ((𝒟.proj c '' P ∪ (𝒟.glueC c k hk).nodalPts) ∩ connectedComponent ζ).ncard := by
  have hcase : ∀ p ∈ {p ∈ (P ∪ X.nodalPts) ∩ 𝒟.part c ζ | ∀ y : nodalPts X, y.1 = p → c.at' y = 0},
      p ∈ P ∨ ∃ y : nodalPts X, c.at' y = 0 ∧ y.1 = p := by
    rintro p ⟨⟨hi | hp, -⟩, h⟩
    · exact Or.inl hi
    · exact Or.inr ⟨⟨p, hp⟩, h ⟨p, hp⟩ rfl, rfl⟩
  have hdom : ∀ p ∈ {p ∈ (P ∪ X.nodalPts) ∩ 𝒟.part c ζ | ∀ y : nodalPts X, y.1 = p → c.at' y = 0}, p ∈ 𝒟.dom c := fun p hp => by
    rcases hcase p hp with hi | ⟨y, hy, rfl⟩
    · exact hPd hi
    · exact (nodal_mem_dom_iff y).2 hy
  have hnf : (𝒟.glueC c k hk).nodalPts.Finite := (p1so_special_finite (𝒟.glueC c k hk)).subset subset_union_right
  refine ncard_le_ncard_of_injOn (𝒟.proj c) (fun p hp => ?_) (fun p hp q hq hpq => ?_)
    (((hPf.image _).union hnf).subset inter_subset_left)
  · refine ⟨?_, (mem_part_iff (hdom p hp)).1 hp.1.2⟩
    rcases hcase p hp with hi | ⟨y, hy, rfl⟩
    · exact Or.inl ⟨p, hi, rfl⟩
    · exact Or.inr ((mem_nodalPts_glueC hk).2 ⟨y, hy, rfl⟩)
  · rcases hcase p hp with hi | ⟨y, hy, rfl⟩
    · exact hPi p hi q (hdom q hq) hpq
    · exact (proj_nodal_eq_iff hy (hdom q hq)).1 hpq

/-- **A sphere with at most two special points**: if every constituent has at least two special points, it has exactly two. -/
theorem ncard_le_two_of_sphere (hPf : P.Finite) (hPd : P ⊆ 𝒟.dom c)
    (hPi : ∀ p ∈ P, ∀ q ∈ 𝒟.dom c, 𝒟.proj c p = 𝒟.proj c q → p = q) (hc : LongNecks c) (ζ : 𝒟.Glued c)
    [SimplyConnectedSpace (connectedComponent ζ)]
    (h2 : ((𝒟.proj c '' P ∪ (𝒟.glueC c k hk).nodalPts) ∩ connectedComponent ζ).ncard ≤ 2)
    (h : ∀ p ∈ 𝒟.part c ζ, 2 ≤ ((P ∪ X.nodalPts) ∩ connectedComponent p).ncard) :
    ∀ p ∈ 𝒟.part c ζ, ((P ∪ X.nodalPts) ∩ connectedComponent p).ncard = 2 := by
  classical
  have : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  choose r hr using exists_nodeOf (X := X)
  have h3 := card_glued_lt (𝒟 := 𝒟) GWMemoir.Neck.isCutoff_stdCutoff hc ζ r hr
  set N := {e : X.nodes // c.at' (r e) ≠ 0 ∧ (r e).1 ∈ 𝒟.part c ζ} with hN
  set A := {C : ConnectedComponents X.S // C.out ∈ 𝒟.part c ζ} with hA
  let _ : Fintype A := Fintype.ofFinite A
  let _ : Fintype N := Fintype.ofFinite N
  have hnf : X.nodalPts.Finite := (p1so_special_finite X).subset subset_union_right
  have hfin : ((P ∪ X.nodalPts) ∩ 𝒟.part c ζ).Finite := (hPf.union hnf).subset inter_subset_left
  -- at most two unglued points, and two points for every glued pair
  have h4 : ((P ∪ X.nodalPts) ∩ 𝒟.part c ζ).ncard ≤ 2 + 2 * Fintype.card N := by
    have h5 : (P ∪ X.nodalPts) ∩ 𝒟.part c ζ ⊆
        {p ∈ (P ∪ X.nodalPts) ∩ 𝒟.part c ζ | ∀ y : nodalPts X, y.1 = p → c.at' y = 0} ∪
          ((Finset.univ : Finset (N × Bool)).image fun z =>
            if z.2 then (r z.1.1).1 else (partner (r z.1.1)).1 : Finset X.S) := by
      intro p hp
      by_cases h : ∀ y : nodalPts X, y.1 = p → c.at' y = 0
      · exact Or.inl ⟨hp, h⟩
      · push Not at h
        obtain ⟨y, rfl, hy⟩ := h
        refine Or.inr ?_
        rw [Finset.coe_image]
        rcases nodeOf_eq_iff.1 (hr (nodeOf y)) with h1 | h1
        · have hmem : c.at' (r (nodeOf y)) ≠ 0 ∧ (r (nodeOf y)).1 ∈ 𝒟.part c ζ := by
            rw [← h1]; exact ⟨hy, hp.2⟩
          exact ⟨(⟨nodeOf y, hmem⟩, true), by simp, by simp [← h1]⟩
        · have h6 : r (nodeOf y) = partner y :=
            (partner_partner _).symm.trans (congrArg partner h1.symm)
          have hmem : c.at' (r (nodeOf y)) ≠ 0 ∧ (r (nodeOf y)).1 ∈ 𝒟.part c ζ := by
            rw [h6]; exact ⟨by rwa [c.at_partner], partner_mem_part hy hp.2⟩
          exact ⟨(⟨nodeOf y, hmem⟩, false), by simp,
            congrArg Subtype.val ((congrArg partner h6).trans (partner_partner y))⟩
    refine (ncard_le_ncard h5 ((hfin.subset (sep_subset _ _)).union (Finset.finite_toSet _))).trans
      ((ncard_union_le _ _).trans (Nat.add_le_add ((ncard_unglued_le hk hPf hPd hPi ζ).trans h2) ?_))
    rw [ncard_coe_finset]
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]
  -- the sum over the constituents
  have h5 : ∑ C : A, ((P ∪ X.nodalPts) ∩ connectedComponent C.1.out).ncard ≤ ((P ∪ X.nodalPts) ∩ 𝒟.part c ζ).ncard := by
    have hmap : ∀ p ∈ hfin.toFinset, p1soK X p ∈ (Finset.univ : Finset A).image Subtype.val := fun p hp => by
      rw [Finite.mem_toFinset] at hp
      exact Finset.mem_image.2 ⟨⟨_, (mem_part_of_mk_eq (p1soK_out _)).2 hp.2⟩, Finset.mem_univ _, rfl⟩
    rw [ncard_eq_toFinset_card _ hfin, Finset.card_eq_sum_card_fiberwise hmap,
      Finset.sum_image fun _ _ _ _ h => Subtype.ext h]
    refine Finset.sum_le_sum fun C _ => ?_
    rw [← ncard_coe_finset]
    refine ncard_le_ncard (fun p hp => ?_) (Finset.finite_toSet _)
    rw [Finset.mem_coe, Finset.mem_filter, Finite.mem_toFinset]
    exact ⟨⟨hp.1, (mem_part_congr hp.2).2 C.2⟩, (p1soK_eq.2 hp.2).trans (p1soK_out _)⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h3
  have h6 : ∑ C : A, ((P ∪ X.nodalPts) ∩ connectedComponent C.1.out).ncard ≤ ∑ C : A, 2 := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]; omega
  have h7 : ∀ C : A, 2 = ((P ∪ X.nodalPts) ∩ connectedComponent C.1.out).ncard := fun C =>
    (Finset.sum_eq_sum_iff_of_le fun C _ => h _ C.2).1 (le_antisymm (Finset.sum_le_sum fun C _ => h _ C.2) h6) C (Finset.mem_univ _)
  intro p hp
  have h8 : connectedComponent (p1soK X p).out = connectedComponent p := p1soK_eq'.1 (p1soK_out _)
  rw [← h8]
  exact (h7 ⟨p1soK X p, (mem_part_of_mk_eq (p1soK_out _)).2 hp⟩).symm

/-- **The constituents of a component which is not stable**, if they are stable or spheres with two special points. -/
theorem constituents_of_unstable (hPf : P.Finite) (hPd : P ⊆ 𝒟.dom c)
    (hPi : ∀ p ∈ P, ∀ q ∈ 𝒟.dom c, 𝒟.proj c p = 𝒟.proj c q → p = q) (hc : LongNecks c) (ζ : 𝒟.Glued c)
    (hζ : IsUnstableOn (𝒟.glueC c k hk) (𝒟.proj c '' P) (connectedComponent ζ))
    (h : ∀ p ∈ 𝒟.part c ζ, IsUnstableOn X P (connectedComponent p) →
      SimplyConnectedSpace (connectedComponent p) ∧ ((P ∪ X.nodalPts) ∩ connectedComponent p).ncard = 2) :
    ∀ p ∈ 𝒟.part c ζ, SimplyConnectedSpace (connectedComponent p) ∧ ((P ∪ X.nodalPts) ∩ connectedComponent p).ncard = 2 := by
  classical
  rcases hζ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have : SimplyConnectedSpace (connectedComponent ζ) := h1
    have hs : ∀ p ∈ 𝒟.part c ζ, SimplyConnectedSpace (connectedComponent p) := fun p hp =>
      simplyConnected_of_mem_part (𝒟 := 𝒟) GWMemoir.Neck.isCutoff_stdCutoff hc ζ hp
    refine fun p hp => ⟨hs p hp, ncard_le_two_of_sphere hk hPf hPd hPi hc ζ h2 (fun q hq => ?_) p hp⟩
    by_contra hcon
    have := (h q hq (Or.inl ⟨hs q hq, by omega⟩)).2
    omega
  · -- the glued surface is connected and has no special points
    have hsp : (𝒟.glueC c k hk).special = (𝒟.glueC c k hk).nodalPts := by
      ext z
      exact ⟨fun h => h.resolve_left fun ⟨i, _⟩ => i.elim0, Or.inr⟩
    have hsp' : X.special = X.nodalPts := by
      ext z
      exact ⟨fun h => h.resolve_left fun ⟨i, _⟩ => i.elim0, Or.inr⟩
    have h3 : (𝒟.glueC c k hk).special ∩ connectedComponent ζ = ∅ := by
      rw [hsp]; exact subset_empty_iff.1 ((inter_subset_inter_left _ subset_union_right).trans h2.subset)
    have hall := mem_component_of_no_special h3
    have hP : P = ∅ := eq_empty_of_forall_notMem fun p hp => by
      have : 𝒟.proj c p ∈ (𝒟.proj c '' P ∪ (𝒟.glueC c k hk).nodalPts) ∩ connectedComponent ζ := ⟨Or.inl ⟨p, hp, rfl⟩, hall _⟩
      rw [h2] at this; exact this
    subst hP
    have hU : ∀ p, IsUnstableOn X ∅ (connectedComponent p) ↔ X.IsUnstableComponent p := fun p => by
      unfold IsUnstableOn NodalSurface.IsUnstableComponent
      rw [empty_union, hsp']
    have hpart : ∀ p, p ∈ 𝒟.part c ζ := fun p => by
      obtain ⟨z, hzp, hz⟩ := (infinite_off_discs 𝒟 p).nonempty
      have hzd : z ∈ 𝒟.dom c := mem_dom_of_not_mem fun x hx => hz (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
      exact (mem_part_congr hzp).1 ((mem_part_iff hzd).2 (hall _))
    have hzero : ∀ p, SimplyConnectedSpace (connectedComponent p) → (X.special ∩ connectedComponent p).ncard = 2 →
        0 ≤ stabilityNumber X p := fun p _ h5 => by rw [stabilityNumber, h5]; omega
    have hnn : ∀ p, 0 ≤ stabilityNumber X p := fun p => by
      by_cases hp : X.IsUnstableComponent p
      · obtain ⟨h4, h5⟩ := h p (hpart p) ((hU p).2 hp)
        rw [empty_union, ← hsp'] at h5
        exact hzero p h4 h5
      · exact zero_le_one.trans (one_le_stabilityNumber hp)
    let _ : Fintype (ConnectedComponents X.S) := Fintype.ofFinite _
    have h6 := sum_stabilityNumber (X := X)
    have h7 := (stabilityNumber_of_no_special h3).2
    have h8 : stabilityNumber (𝒟.glueC c k hk) ζ ≤ 0 := stabilityNumber_nonpos (Or.inr ⟨h1, h3⟩)
    rw [h7, arithGenus_gluedC] at h8
    have h9 : ∑ C : ConnectedComponents X.S, stabilityNumber X C.out = 0 :=
      le_antisymm (by rw [h6]; push_cast; omega) (Finset.sum_nonneg fun C _ => hnn _)
    intro p hp
    refine h p hp ((hU p).2 ?_)
    by_contra hcon
    have h10 := (Finset.sum_eq_zero_iff_of_nonneg fun C _ => hnn _).1 h9 (p1soK X p) (Finset.mem_univ _)
    have h11 : connectedComponent (p1soK X p).out = connectedComponent p := p1soK_eq'.1 (p1soK_out _)
    have h12 := one_le_stabilityNumber fun h => hcon ((isUnstableComponent_congr h11).1 h)
    omega

end One

/-! ## 2. Disjoint unions -/

section Multi

variable {I : Type} [Finite I]

/-- The inclusion of a piece. -/
def inc (Z : I → NodalSurface 0) (c : I) (x : (Z c).S) : (NodedSurface.sigma Z).S := ⟨c, x⟩

theorem inc_injective (Z : I → NodalSurface 0) (c : I) : Injective (inc Z c) := sigma_mk_injective (β := fun c => (Z c).S)

theorem connectedComponent_inc (Z : I → NodalSurface 0) (c : I) (x : (Z c).S) :
    connectedComponent (inc Z c x) = inc Z c '' connectedComponent x :=
  connectedComponent_sigma (M := fun c => (Z c).S) c x

/-- The component of a point of the piece `Z c`. -/
def pieceHomeo (Z : I → NodalSurface 0) (c : I) (x : (Z c).S) : connectedComponent x ≃ₜ connectedComponent (inc Z c x) :=
  ((IsClosedEmbedding.sigmaMk (σ := fun c => (Z c).S) (i := c)).isEmbedding.homeomorphImage _).trans
    (Homeomorph.setCongr (connectedComponent_inc Z c x).symm)

theorem image_piece (Z : I → NodalSurface 0) (F : Set (NodedSurface.sigma Z).S) (c : I) (x : (Z c).S) :
    inc Z c '' ((inc Z c ⁻¹' F ∪ (Z c).nodalPts) ∩ connectedComponent x) =
      (F ∪ (NodedSurface.sigma Z).nodalPts) ∩ connectedComponent (inc Z c x) := by
  rw [connectedComponent_inc]
  ext w
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    exact ⟨h1.imp id fun h => nodal_piece.2 h, y, h2, rfl⟩
  · rintro ⟨h1, y, h2, rfl⟩
    exact ⟨y, ⟨h1.imp id fun h => (nodal_piece (z := inc Z c y)).1 h, h2⟩, rfl⟩

theorem ncard_piece (Z : I → NodalSurface 0) (F : Set (NodedSurface.sigma Z).S) (c : I) (x : (Z c).S) :
    ((inc Z c ⁻¹' F ∪ (Z c).nodalPts) ∩ connectedComponent x).ncard =
      ((F ∪ (NodedSurface.sigma Z).nodalPts) ∩ connectedComponent (inc Z c x)).ncard := by
  rw [← image_piece, ncard_image_of_injective _ (inc_injective Z c)]

theorem simplyConnected_piece {Z : I → NodalSurface 0} {c : I} {x : (Z c).S} :
    SimplyConnectedSpace (connectedComponent x) ↔ SimplyConnectedSpace (connectedComponent (inc Z c x)) :=
  ⟨fun _ => (pieceHomeo Z c x).symm.toHomotopyEquiv.simplyConnectedSpace,
    fun _ => (pieceHomeo Z c x).toHomotopyEquiv.simplyConnectedSpace⟩

/-- **Stability on a piece.** -/
theorem isUnstableOn_piece (Z : I → NodalSurface 0) (F : Set (NodedSurface.sigma Z).S) (c : I) (x : (Z c).S) :
    IsUnstableOn (Z c) (inc Z c ⁻¹' F) (connectedComponent x) ↔
      (NodedSurface.sigma Z).IsUnstableFor (F ∪ (NodedSurface.sigma Z).nodalPts) (inc Z c x) := by
  refine or_congr (and_congr simplyConnected_piece (by rw [ncard_piece])) (and_congr ⟨fun h => ?_, fun h => ?_⟩ ?_)
  · exact commute_of_homeomorph (pieceHomeo Z c x).symm h
  · exact commute_of_homeomorph (pieceHomeo Z c x) h
  · rw [← image_piece, image_eq_empty]

variable {Y : I → NodalSurface 0} {𝒟 : MultiDisks Y} {a : MultiPar Y} {k : ∀ c, AlmostComplexStructure E2 (Y c).S}
  (hk : ∀ c, (𝒟 c).AgreesOn (k c))

/-- **The constituents of a component of the glued surface which is not stable**: if they are stable or spheres with two special
points, then all are spheres with two special points. `F` is a finite set in the core; the special points are those of `F` and the
nodal points. -/
theorem MultiDisks.constituents_of_unstable {F : Set (NodedSurface.sigma Y).S} (hF : F.Finite) (hFc : F ⊆ 𝒟.core a)
    (hc : ∀ c, LongNecks (a c)) (ζ : (𝒟.glued a hk).S)
    (hζ : (𝒟.glued a hk).IsUnstableFor (𝒟.proj a hk '' F ∪ (𝒟.glued a hk).nodalPts) ζ)
    (h : ∀ p ∈ 𝒟.dom a, 𝒟.proj a hk p ∈ connectedComponent ζ →
      (NodedSurface.sigma Y).IsUnstableFor (F ∪ (NodedSurface.sigma Y).nodalPts) p →
      SimplyConnectedSpace (connectedComponent p) ∧ ((F ∪ (NodedSurface.sigma Y).nodalPts) ∩ connectedComponent p).ncard = 2) :
    ∀ p ∈ 𝒟.dom a, 𝒟.proj a hk p ∈ connectedComponent ζ →
      SimplyConnectedSpace (connectedComponent p) ∧ ((F ∪ (NodedSurface.sigma Y).nodalPts) ∩ connectedComponent p).ncard = 2 := by
  obtain ⟨c, ζ⟩ := ζ
  let Z : I → NodalSurface 0 := fun c => (𝒟 c).glueC (a c) (k c) (hk c)
  have hcomp : ∀ q : (Z c).S, inc Z c q ∈ connectedComponent (inc Z c ζ) ↔ q ∈ connectedComponent ζ := fun q => by
    rw [connectedComponent_inc]; exact (inc_injective Z c).mem_set_image
  have himg : (𝒟 c).proj (a c) '' (inc Y c ⁻¹' F) = inc Z c ⁻¹' (𝒟.proj a hk '' F) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩; exact ⟨inc Y c p, hp, rfl⟩
    · rintro ⟨⟨c', p⟩, hp, h⟩
      obtain rfl : c' = c := congrArg Sigma.fst h
      exact ⟨p, hp, inc_injective Z c' h⟩
  have key := SFT.constituents_of_unstable (𝒟 := 𝒟 c) (c := a c) (hk c) (P := inc Y c ⁻¹' F) (hF.preimage (inc_injective Y c).injOn)
    (fun p hp => MultiDisks.core_subset_dom (hFc hp))
    (fun p hp q hq hpq => inc_injective Y c
      (MultiDisks.eq_of_proj_eq hk (p := inc Y c p) (q := inc Y c q) (hFc hp) hq (congrArg (inc Z c) hpq))) (hc c) ζ
    (by rw [himg]; exact (isUnstableOn_piece Z (𝒟.proj a hk '' F) c ζ).2 hζ)
    (fun p hp hu => by
      -- a point of `S°` on the component of `p`
      obtain ⟨z, hzp, hz⟩ := (infinite_off_discs (𝒟 c) p).nonempty
      have hzd : z ∈ (𝒟 c).dom (a c) := mem_dom_of_not_mem fun x hx => hz (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
      have hzc : connectedComponent p = connectedComponent z := connectedComponent_eq hzp
      rw [hzc] at hu ⊢
      obtain ⟨h1, h2⟩ := h (inc Y c z) hzd ((hcomp _).2 ((mem_part_iff hzd).1 ((mem_part_congr hzp).2 hp)))
        ((isUnstableOn_piece Y F c z).1 hu)
      exact ⟨simplyConnected_piece.2 h1, (ncard_piece Y F c z).trans h2⟩)
  rintro ⟨c', p⟩ hp hpζ
  obtain ⟨y, hy, hy'⟩ : 𝒟.proj a hk (inc Y c' p) ∈ inc Z c '' connectedComponent ζ := by
    rw [← connectedComponent_inc]; exact hpζ
  obtain rfl : c = c' := congrArg Sigma.fst hy'
  have hy2 : y = (𝒟 c).proj (a c) p := inc_injective Z c hy'
  obtain ⟨h1, h2⟩ := key p ((mem_part_iff hp).2 (hy2 ▸ hy))
  exact ⟨simplyConnected_piece.1 h1, (ncard_piece Y F c p).symm.trans h2⟩

end Multi

end SFT
