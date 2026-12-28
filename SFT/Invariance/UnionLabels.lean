import SFT.Invariance.DecompositionPart
import SFT.Invariance.MarkedBlock
import SFT.Hamiltonian.DecoOrder

/-!
# The decoration of a union of two parts with a common part

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.6 and 2.3; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

Let `α` be a building with one floor and without trivial cylinders, covered by two parts `W₁`, `W₂` whose common part has no free punctures. So each free puncture of `α` lies in exactly one of the two parts.

* `Building.IsUnionDeco`: the decoration `e` of a building `β ≅ α` which belongs to decorations `d₁`, `d₂` of the two parts: first the ends of `W₂`, then those of `W₁`, with the markers of `d₁` and `d₂`. The punctures are given as points, so parts which are isomorphic to each other are allowed.
* **`Building.exists_isUnionDeco`**: it exists.
* `Building.IsUnionDeco.map_orbit`: the orbits at the ends of `e`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] {δ : WeightSequence J}

namespace Building

variable {bp : orbits H → Q} {α β γ : Building H 3 (δ.δ 0).δ} {W W₁ W₂ : Set α.dom.S}

/-- The limits along rays at the points of a part are those of the building. -/
theorem isDirLimit_part (hW : α.data.IsPart W 0 0) (y : (part hW).dom.S) (v : E2) (q : Q) : (part hW).dom.IsDirLimit (part hW).data.u y v q ↔ α.dom.IsDirLimit α.data.u (partIncl hW y) v q := by
  have h1 := (agree_part hW).isDirLimit_iff (y := y) (v := v) (q := q)
  rwa [show tm (part hW).dom α.dom (partIncl hW) y v = v from congrArg (fun L : E2 →L[ℝ] E2 => L v) (NodedSurface.tm_incl α.dom hW.clopen y)] at h1

/-- **The decoration of a union** `g : α ≅ β`, `α = W₁ ∪ W₂`, which belongs to the decorations `d₁`, `d₂` of the parts. The ends of `W₂` stand before those of `W₁`. -/
structure IsUnionDeco (h₁ : α.data.IsPart W₁ 0 0) (h₂ : α.data.IsPart W₂ 0 0) (g : Iso α β) (d₁ : Deco bp (part h₁)) (d₂ : Deco bp (part h₂)) (e : Deco bp β) : Prop where
  N : e.N = (d₂.N.map (partIncl h₂) ++ d₁.N.map (partIncl h₁)).map g.φ.φ
  P : e.P = (d₂.P.map (partIncl h₂) ++ d₁.P.map (partIncl h₁)).map g.φ.φ
  /-- The markers at the ends of the part `W₁`. -/
  ray₁ : ∀ y, y ∈ (part h₁).data.pos ∨ y ∈ (part h₁).data.neg → e.ray (g.φ.φ (partIncl h₁ y)) = g.φ.D (partIncl h₁ y) (d₁.ray y)
  /-- The markers at the ends of the part `W₂`. -/
  ray₂ : ∀ y, y ∈ (part h₂).data.pos ∨ y ∈ (part h₂).data.neg → e.ray (g.φ.φ (partIncl h₂ y)) = g.φ.D (partIncl h₂ y) (d₂.ray y)

section Exists

variable (h0 : α.data.top = 0) (hcyl : ∀ z, ¬ α.data.IsTrivialCyl z) (h₁ : α.data.IsPart W₁ 0 0) (h₂ : α.data.IsPart W₂ 0 0) (hc : α.data.IsPart (W₁ ∩ W₂) 0 0) (hcov : W₁ ∪ W₂ = univ)
  (hN : (part hc).data.neg = ∅) (hP : (part hc).data.pos = ∅) (d₁ : Deco bp (part h₁)) (d₂ : Deco bp (part h₂))

theorem mem_of_partIncl (hW : α.data.IsPart W 0 0) (y : (part hW).dom.S) : partIncl hW y ∈ W := (α.dom.range_incl hW.clopen).subset ⟨y, rfl⟩

theorem partIncl_injective (hW : α.data.IsPart W 0 0) : Injective (partIncl hW) := (agree_part hW).emb.injective

include h0 hcyl hN hP in
/-- A free puncture does not lie in the common part. -/
theorem notMem_common {x : α.dom.S} (hx : x ∈ α.data.pos ∨ x ∈ α.data.neg) (hx1 : x ∈ W₁) : x ∉ W₂ := fun hx2 => by
  have hp : α.IsPlain := ⟨h0, hcyl⟩
  obtain ⟨y, rfl⟩ := (α.dom.range_incl hc.clopen).superset ⟨hx1, hx2⟩
  rcases hx with h | h
  · exact (hP ▸ (hp.pos_part hc y).1 h : y ∈ (∅ : Set _))
  · exact (hN ▸ (hp.neg_part hc y).1 h : y ∈ (∅ : Set _))

include h0 hcyl hc hcov hN hP in
/-- **The decoration of the union exists**, on `α` itself. -/
theorem exists_isUnionDeco_refl : ∃ e : Deco bp α, e.N = d₂.N.map (partIncl h₂) ++ d₁.N.map (partIncl h₁) ∧ e.P = d₂.P.map (partIncl h₂) ++ d₁.P.map (partIncl h₁) ∧
    (∀ y, y ∈ (part h₁).data.pos ∨ y ∈ (part h₁).data.neg → e.ray (partIncl h₁ y) = d₁.ray y) ∧ ∀ y, y ∈ (part h₂).data.pos ∨ y ∈ (part h₂).data.neg → e.ray (partIncl h₂ y) = d₂.ray y := by
  classical
  have hp : α.IsPlain := ⟨h0, hcyl⟩
  have hdis : ∀ {x}, x ∈ α.data.pos ∨ x ∈ α.data.neg → x ∈ W₁ → x ∉ W₂ := fun hx => notMem_common h0 hcyl hc hN hP hx
  have fr₁ : ∀ {y}, y ∈ (part h₁).data.pos ∨ y ∈ (part h₁).data.neg → partIncl h₁ y ∈ α.data.pos ∨ partIncl h₁ y ∈ α.data.neg := fun {y} => Or.imp (hp.pos_part h₁ y).2 (hp.neg_part h₁ y).2
  have fr₂ : ∀ {y}, y ∈ (part h₂).data.pos ∨ y ∈ (part h₂).data.neg → partIncl h₂ y ∈ α.data.pos ∨ partIncl h₂ y ∈ α.data.neg := fun {y} => Or.imp (hp.pos_part h₂ y).2 (hp.neg_part h₂ y).2
  -- the markers
  have key : ∀ x, ∃ v : E2, v ≠ 0 ∧ (∀ y, y ∈ (part h₁).data.pos ∨ y ∈ (part h₁).data.neg → partIncl h₁ y = x → v = d₁.ray y) ∧ (∀ y, y ∈ (part h₂).data.pos ∨ y ∈ (part h₂).data.neg → partIncl h₂ y = x → v = d₂.ray y) := fun x => by
    by_cases a1 : ∃ y, (y ∈ (part h₁).data.pos ∨ y ∈ (part h₁).data.neg) ∧ partIncl h₁ y = x
    · obtain ⟨y, hy, rfl⟩ := a1
      refine ⟨d₁.ray y, d₁.ray_ne y, fun y' _ e => by rw [partIncl_injective h₁ e], fun y' _ e => ?_⟩
      exact (hdis (fr₁ hy) (mem_of_partIncl h₁ y) (e ▸ mem_of_partIncl h₂ y')).elim
    · by_cases a2 : ∃ y, (y ∈ (part h₂).data.pos ∨ y ∈ (part h₂).data.neg) ∧ partIncl h₂ y = x
      · obtain ⟨y, hy, rfl⟩ := a2
        exact ⟨d₂.ray y, d₂.ray_ne y, fun y' h e => (a1 ⟨y', h, e⟩).elim, fun y' _ e => by rw [partIncl_injective h₂ e]⟩
      · obtain ⟨v, hv⟩ := exists_ne (0 : E2)
        exact ⟨v, hv, fun y' h e => (a1 ⟨y', h, e⟩).elim, fun y' h e => (a2 ⟨y', h, e⟩).elim⟩
  choose ray r0 r1 r2 using key
  have cov : ∀ x, (∃ y, partIncl h₁ y = x) ∨ ∃ y, partIncl h₂ y = x := fun x => (hcov.superset (mem_univ x)).imp (fun h => (α.dom.range_incl h₁.clopen).superset h) fun h => (α.dom.range_incl h₂.clopen).superset h
  refine ⟨{
    N := d₂.N.map (partIncl h₂) ++ d₁.N.map (partIncl h₁)
    P := d₂.P.map (partIncl h₂) ++ d₁.P.map (partIncl h₁)
    nodupN := ?_
    nodupP := ?_
    memN := fun x => ?_
    memP := fun x => ?_
    ray := ray
    ray_ne := r0
    lim := fun x hx o ho => ?_ }, rfl, rfl, fun y hy => r1 _ y hy rfl, fun y hy => r2 _ y hy rfl⟩
  · refine List.nodup_append'.2 ⟨d₂.nodupN.map (partIncl_injective h₂), d₁.nodupN.map (partIncl_injective h₁), fun x hx hx' => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y', hy', e⟩ := List.mem_map.1 hx'
    exact hdis (fr₁ (Or.inr ((d₁.memN y').1 hy'))) (mem_of_partIncl h₁ y') (e ▸ mem_of_partIncl h₂ y)
  · refine List.nodup_append'.2 ⟨d₂.nodupP.map (partIncl_injective h₂), d₁.nodupP.map (partIncl_injective h₁), fun x hx hx' => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y', hy', e⟩ := List.mem_map.1 hx'
    exact hdis (fr₁ (Or.inl ((d₁.memP y').1 hy'))) (mem_of_partIncl h₁ y') (e ▸ mem_of_partIncl h₂ y)
  · rw [List.mem_append, List.mem_map, List.mem_map]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      exacts [(hp.neg_part h₂ y).2 ((d₂.memN y).1 hy), (hp.neg_part h₁ y).2 ((d₁.memN y).1 hy)]
    · intro hx
      rcases cov x with ⟨y, rfl⟩ | ⟨y, rfl⟩
      exacts [Or.inr ⟨y, (d₁.memN y).2 ((hp.neg_part h₁ y).1 hx), rfl⟩, Or.inl ⟨y, (d₂.memN y).2 ((hp.neg_part h₂ y).1 hx), rfl⟩]
  · rw [List.mem_append, List.mem_map, List.mem_map]
    constructor
    · rintro (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
      exacts [(hp.pos_part h₂ y).2 ((d₂.memP y).1 hy), (hp.pos_part h₁ y).2 ((d₁.memP y).1 hy)]
    · intro hx
      rcases cov x with ⟨y, rfl⟩ | ⟨y, rfl⟩
      exacts [Or.inr ⟨y, (d₁.memP y).2 ((hp.pos_part h₁ y).1 hx), rfl⟩, Or.inl ⟨y, (d₂.memP y).2 ((hp.pos_part h₂ y).1 hx), rfl⟩]
  · rcases cov x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · have hy := hx.imp (hp.pos_part h₁ y).1 (hp.neg_part h₁ y).1
      rw [r1 _ y hy rfl]
      exact (isDirLimit_part h₁ y _ _).1 (d₁.lim y hy o (((agree_part h₁).orbit y).trans ho))
    · have hy := hx.imp (hp.pos_part h₂ y).1 (hp.neg_part h₂ y).1
      rw [r2 _ y hy rfl]
      exact (isDirLimit_part h₂ y _ _).1 (d₂.lim y hy o (((agree_part h₂).orbit y).trans ho))

include h0 hcyl hc hcov hN hP in
/-- **The decoration of the union exists**, on every building `β` with an isomorphism `g : α ≅ β`. -/
theorem exists_isUnionDeco (g : Iso α β) : ∃ e : Deco bp β, IsUnionDeco h₁ h₂ g d₁ d₂ e := by
  obtain ⟨e, e1, e2, e3, e4⟩ := exists_isUnionDeco_refl h0 hcyl h₁ h₂ hc hcov hN hP d₁ d₂
  exact ⟨e.map g, congrArg (List.map g.φ.φ) e1, congrArg (List.map g.φ.φ) e2, fun y hy => (Deco.map_ray g e _).trans (congrArg _ (e3 y hy)), fun y hy => (Deco.map_ray g e _).trans (congrArg _ (e4 y hy))⟩

end Exists

/-- **The orbits at the ends of the union.** -/
theorem IsUnionDeco.map_orbit {h₁ : α.data.IsPart W₁ 0 0} {h₂ : α.data.IsPart W₂ 0 0} {g : Iso α β} {d₁ : Deco bp (part h₁)} {d₂ : Deco bp (part h₂)} {e : Deco bp β} (h : IsUnionDeco h₁ h₂ g d₁ d₂ e) :
    e.N.map β.data.orbit = d₂.N.map (part h₂).data.orbit ++ d₁.N.map (part h₁).data.orbit ∧ e.P.map β.data.orbit = d₂.P.map (part h₂).data.orbit ++ d₁.P.map (part h₁).data.orbit := by
  have ho := g.orbit le_rfl (δ.δ 0).pos (δ.δ 0).lt
  have k₁ : ∀ y, β.data.orbit (g.φ.φ (partIncl h₁ y)) = (part h₁).data.orbit y := fun y => (ho _).trans ((agree_part h₁).orbit y).symm
  have k₂ : ∀ y, β.data.orbit (g.φ.φ (partIncl h₂ y)) = (part h₂).data.orbit y := fun y => (ho _).trans ((agree_part h₂).orbit y).symm
  constructor
  · rw [h.N, List.map_map, List.map_append, List.map_map, List.map_map]
    exact congrArg₂ _ (List.map_congr_left fun y _ => k₂ y) (List.map_congr_left fun y _ => k₁ y)
  · rw [h.P, List.map_map, List.map_append, List.map_map, List.map_map]
    exact congrArg₂ _ (List.map_congr_left fun y _ => k₂ y) (List.map_congr_left fun y _ => k₁ y)

/-- The decoration of the union is carried along isomorphisms. -/
theorem IsUnionDeco.map {h₁ : α.data.IsPart W₁ 0 0} {h₂ : α.data.IsPart W₂ 0 0} {g : Iso α β} {d₁ : Deco bp (part h₁)} {d₂ : Deco bp (part h₂)} {e : Deco bp β} (h : IsUnionDeco h₁ h₂ g d₁ d₂ e) (f : Iso β γ) :
    IsUnionDeco h₁ h₂ (g.trans f) d₁ d₂ (e.map f) where
  N := (congrArg (List.map f.φ.φ) h.N).trans (List.map_map ..)
  P := (congrArg (List.map f.φ.φ) h.P).trans (List.map_map ..)
  ray₁ y hy := (Deco.map_ray f e _).trans ((congrArg _ (h.ray₁ y hy)).trans (DFunLike.congr_fun (NodedSurface.Iso.D_trans g.φ f.φ _) _).symm)
  ray₂ y hy := (Deco.map_ray f e _).trans ((congrArg _ (h.ray₂ y hy)).trans (DFunLike.congr_fun (NodedSurface.Iso.D_trans g.φ f.φ _) _).symm)

end Building

end SFT
