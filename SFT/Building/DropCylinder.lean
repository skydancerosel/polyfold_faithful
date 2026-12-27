import GWMemoir.General.StabilizationMapGlued

/-!
# Removing trivial cylinders, 1: chains of spheres and the product of the gluing constants

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6 (buildings, trivial cylinders, gluing);
Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4 and 7.

A chain of `k` trivial cylinders between two punctures of a building is, on the level of the domain, a chain of `k` spheres, each with two special points, between the
two points of a nodal pair `x ~ x'`; a chain which begins at a free puncture is a chain of spheres attached at a point `x` which is not nodal. The additional points on the
trivial cylinders are forgotten. Such a chain is built from the inside: `DiscAt.next` attaches one sphere at the point `x`, and the same point `x` of the old surface is the point at which the next
sphere is attached.

* `DiscAt`, `DiscAt.next`, `DiscAt.chain`: a surface with discs and a disc at a point `x`; the surface with a chain of `k` spheres at `x`.
* `DiscAt.nodes D k y`: the nodal points of the chain which belong to the pair of `y` (`k + 1` nodal pairs), if `y` belongs to the pair of `x`.
* `DiscAt.DropPar`: the constants after the removal of the chain.
* **`DiscAt.DropPar.eq_prod`**: the constant is the product `a₁ ⋯ a_{k+1}` of the constants of the chain, divided by `4 ^ k`; the discs on the spheres are `2 ζ` and `2 / ζ`, so with the coordinates `ζ` and
  `1 / ζ` on the spheres in place of them it is the product.
* **`DiscAt.exists_stabilizesTo_chain`**: the surface glued with the chain has the surface glued without it as its stabilization, for all constants of absolute value `< 1`, also if some of them are `0`.
* `contDiffAt_discThrough`: a disc `z e^{g(z)}`, continued through a neck `z w = a`, is `a · ω e^{g(a ω)}`, `ω = 1 / w`, smooth in `(a, ω)` also at `a = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace SFT

open GWMemoir GWMemoir.General GWMemoir.General.MarkedSurface

/-! ## 1. Chains of spheres -/

/-- **A marked surface with discs at the nodal points and a disc `ψ` at a point `x`**, nodal or not. -/
structure DiscAt (L : Type) where
  β : MarkedSurface L
  𝒟 : SmallDiskStructure β.X
  x : β.X.S
  ψ : OpenPartialHomeomorph β.X.S ℂ
  disk : AttachDisk 𝒟 x ψ

namespace DiscAt

variable {L : Type}

/-- **One sphere is attached at `x`**, and the point `x` of the old surface is again the point with the disc. -/
def next (D : DiscAt L) : DiscAt L where
  β := attachMarked D.β D.x
  𝒟 := attachDisks D.𝒟 twoScale D.disk
  x := (Sum.inl D.x : D.β.X.S ⊕ S2)
  ψ := chartInl D.ψ
  disk := attachDisk_base D.disk

/-- **The surface with a chain of `k` spheres at `x`.** -/
def chain (D : DiscAt L) : ℕ → DiscAt L
  | 0 => D
  | k + 1 => (D.chain k).next

/-- The points of the pair of `x`. -/
def AtPair (D : DiscAt L) (y : nodalPts D.β.X) : Prop := y.1 = D.x ∨ (partner y).1 = D.x

/-- The nodal point of the surface with the chain which comes from `y`: the point `y`, or the point `0` of the first sphere in place of `x`. -/
def old (D : DiscAt L) : ∀ k, nodalPts D.β.X → nodalPts (D.chain k).β.X
  | 0 => id
  | k + 1 => fun y => nodeOld (D.chain k).x (D.old k y)

/-- **The nodal pairs of the chain**, one point of each: the pairs in which the spheres are attached one after the other, and the pair of `y`. -/
def nodes (D : DiscAt L) : ∀ k, nodalPts D.β.X → List (nodalPts (D.chain k).β.X)
  | 0 => fun y => [y]
  | k + 1 => fun y => nodeBase (D.chain k).β.X (D.chain k).x :: (D.nodes k y).map (nodeOld (D.chain k).x)

theorem length_nodes (D : DiscAt L) (k : ℕ) (y : nodalPts D.β.X) : (D.nodes k y).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => exact (congrArg (· + 1) ((List.length_map _).trans ih))

/-! ## 2. The constants -/

/-- **The constants after the removal of the chain**: the spheres are removed one after the other, the last one first. -/
def DropPar (D : DiscAt L) : ∀ k, PlumbingPar (D.chain k).β.X → PlumbingPar D.β.X → Prop
  | 0 => fun c c₀ => c₀ = c
  | k + 1 => fun c c₀ => ∃ c', IsDetachPar (D.chain k).x c c' ∧ D.DropPar k c' c₀

theorem exists_dropPar (D : DiscAt L) (k : ℕ) (c : PlumbingPar (D.chain k).β.X) : ∃ c₀, D.DropPar k c c₀ := by
  induction k with
  | zero => exact ⟨c, rfl⟩
  | succ k ih =>
    obtain ⟨c', h⟩ := exists_isDetachPar (D.chain k).x c
    obtain ⟨c₀, h'⟩ := ih c'
    exact ⟨c₀, c', h, h'⟩

private theorem not_atPair_nodeOld (D : DiscAt L) (y : nodalPts D.β.X) : ¬ D.next.AtPair (nodeOld D.x y) := by
  have h : ∀ y : nodalPts D.β.X, (nodeOld D.x y).1 ≠ (Sum.inl D.x : D.β.X.S ⊕ S2) := fun y e => (attachPt_eq_inl.1 e).2 (attachPt_eq_inl.1 e).1
  rintro (e | e)
  · exact h y e
  · exact h (partner y) ((congrArg Subtype.val (partner_nodeOld (x := D.x) y)).symm.trans e)

theorem atPair_next_base (D : DiscAt L) : D.next.AtPair (nodeBase D.β.X D.x) := Or.inl rfl

/-- For a nodal pair away from `x` the constant does not change. -/
theorem DropPar.eq_old {D : DiscAt L} {k : ℕ} {c : PlumbingPar (D.chain k).β.X} {c₀ : PlumbingPar D.β.X} (h : D.DropPar k c c₀) {y : nodalPts D.β.X} (hy : ¬ D.AtPair y) :
    c₀.at' y = c.at' (D.old k y) := by
  have hk : ∀ k, ¬ (D.chain k).AtPair (D.old k y) := fun k => by
    cases k with
    | zero => exact hy
    | succ k => exact not_atPair_nodeOld _ _
  induction k with
  | zero => obtain rfl := h; rfl
  | succ k ih =>
    obtain ⟨c', h1, h2⟩ := h
    exact (ih h2).trans (h1.of_ne (hk k))

private theorem prod_map_cons_map {A B : Type} (f : B → ℂ) (g : A → B) (b : B) (a : A) (l : List A) :
    ((b :: (a :: l).map g).map f).prod = f b * (f (g a) * (l.map fun a => f (g a)).prod) := by
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_map, List.prod_cons, List.prod_cons]; rfl

/-- **The constant of the pair of `x` is the product of the constants of the chain**, divided by `4` for every sphere. -/
theorem DropPar.eq_prod {D : DiscAt L} {k : ℕ} {c : PlumbingPar (D.chain k).β.X} {c₀ : PlumbingPar D.β.X} (h : D.DropPar k c c₀) {y : nodalPts D.β.X} (hy : D.AtPair y) :
    c₀.at' y = ((D.nodes k y).map c.at').prod / 4 ^ k := by
  -- the first pair of the list is the pair at which the next sphere is attached, the other pairs are not
  have hk : ∀ k, ∃ ξ l, D.nodes k y = ξ :: l ∧ (D.chain k).AtPair ξ ∧ ∀ ξ' ∈ l, ¬ (D.chain k).AtPair ξ' := fun k => by
    cases k with
    | zero => exact ⟨y, [], rfl, hy, fun _ h => absurd h List.not_mem_nil⟩
    | succ k =>
      refine ⟨_, _, rfl, atPair_next_base _, fun ξ' h => ?_⟩
      obtain ⟨ξ, -, rfl⟩ := List.mem_map.1 h
      exact not_atPair_nodeOld _ _
  induction k with
  | zero =>
    obtain rfl := h
    change c₀.at' y = c₀.at' y * 1 / 4 ^ 0
    rw [mul_one, pow_zero, div_one]
  | succ k ih =>
    obtain ⟨c', h1, h2⟩ := h
    obtain ⟨ξ, l, e, a, b⟩ := hk k
    have e1 : (l.map c'.at').prod = (l.map fun ξ => c.at' (nodeOld (D.chain k).x ξ)).prod :=
      congrArg List.prod (List.map_congr_left fun ξ' h => h1.of_ne (b ξ' h))
    let b₀ : nodalPts (D.chain (k + 1)).β.X := nodeBase (D.chain k).β.X (D.chain k).x
    let g : nodalPts (D.chain k).β.X → nodalPts (D.chain (k + 1)).β.X := nodeOld (D.chain k).x
    have e0 : D.nodes (k + 1) y = b₀ :: (ξ :: l).map g := congrArg (fun L => b₀ :: List.map g L) e
    have e2 : ((D.nodes (k + 1) y).map c.at').prod = c.at' b₀ * (c.at' (g ξ) * (l.map fun ξ => c.at' (g ξ)).prod) := by
      rw [e0]; exact prod_map_cons_map _ _ _ _ _
    have e3 : c₀.at' y = c'.at' ξ * (l.map c'.at').prod / 4 ^ k := by rw [ih h2, e, List.map_cons, List.prod_cons]
    have e4 : c'.at' ξ = c.at' b₀ * c.at' (g ξ) / 4 := h1.of_eq a
    have e5 : (l.map c'.at').prod = (l.map fun ξ => c.at' (g ξ)).prod := e1
    rw [e2, e3, e4, e5, pow_succ]
    ring

/-! ## 3. The stabilization -/

/-- **An almost complex structure on the surface with the chain**: the given one on the old surface, the standard one on the spheres. -/
def chainJ (D : DiscAt L) (j : AlmostComplexStructure E2 D.β.X.S) : ∀ k, AlmostComplexStructure E2 (D.chain k).β.X.S
  | 0 => j
  | k + 1 => (D.chainJ j k).sum jStd

/-- The almost complex structure is the given one on the disc at `x`. -/
def AgreesAt (D : DiscAt L) (j : AlmostComplexStructure E2 D.β.X.S) : Prop :=
  D.𝒟.AgreesOn j ∧ ∀ q ∈ D.ψ.symm '' closedBall 0 1, j.J q = D.β.X.j.J q

theorem AgreesAt.next {D : DiscAt L} {j : AlmostComplexStructure E2 D.β.X.S} (h : D.AgreesAt j) : D.next.AgreesAt (j.sum jStd) := by
  have h1 : D.next.𝒟.AgreesOn (j.sum jStd) := attach_agreesOn D.disk h.1 h.2
  refine ⟨h1, fun q hq => ?_⟩
  obtain ⟨q', rfl, h3⟩ := (mem_image_chartInl D.disk.target).1 hq
  have h2 := D.disk.norm_image.2 h3
  refine h1 (nodeBase D.β.X D.x) _ ?_
  change _ ∈ (attachChart D.𝒟 D.x D.ψ twoScale (nodeBase D.β.X D.x).1).source ∧ ‖attachChart D.𝒟 D.x D.ψ twoScale (nodeBase D.β.X D.x).1 _‖ ≤ 1
  rw [attachChart_base]
  exact ⟨⟨q', h3.1, rfl⟩, (congrArg norm (chartInl_apply q')).trans_le h3.2⟩

theorem AgreesAt.chain {D : DiscAt L} {j : AlmostComplexStructure E2 D.β.X.S} (h : D.AgreesAt j) (k : ℕ) : (D.chain k).AgreesAt (D.chainJ j k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.next

/-- The marked points are not nodal and lie in none of the discs. -/
structure Off (D : DiscAt L) : Prop where
  node : D.x ∈ D.β.marks → D.x ∉ nodalPts D.β.X
  discs : Disjoint D.𝒟.union D.β.marks
  disc : ∀ q ∈ D.β.marks, q ∈ D.ψ.symm '' closedBall 0 1 → q = D.x

theorem Off.next {D : DiscAt L} (h : D.Off) : D.next.Off := by
  have hmk : ∀ q ∈ D.next.β.marks, ∃ a ∈ D.β.marks, q = attachPt D.β.X D.x a := fun q hq => by
    obtain ⟨l, a, ha, rfl⟩ := mem_iUnion.1 hq
    exact ⟨a, mem_iUnion.2 ⟨l, ha⟩, rfl⟩
  have hx : D.next.x ∉ D.next.β.marks := fun hq => by
    obtain ⟨a, -, e⟩ := hmk _ hq
    exact (attachPt_eq_inl.1 e.symm).2 (attachPt_eq_inl.1 e.symm).1
  refine ⟨fun h1 => absurd h1 hx, disjoint_left.2 fun q hq hqm => ?_, fun q hq hqd => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := hmk q hqm
    obtain ⟨ξ, hξ⟩ := SmallDiskStructure.mem_union.1 hq
    rcases attachDisks_cdisk D.disk hξ with ⟨-, q', h1, h2⟩ | ⟨-, s, h1, -, h2⟩ | ⟨y, hy, -, s, -, -, h2⟩ | ⟨y, hy, -, q', h1, h2⟩
    · obtain ⟨rfl, h4⟩ := attachPt_eq_inl.1 h2
      exact h4 (h.disc _ ha h1)
    · obtain ⟨-, rfl⟩ := attachPt_eq_inr.1 h2
      exact mem_etaS_source.1 h1 rfl
    · obtain ⟨rfl, -⟩ := attachPt_eq_inr.1 h2
      exact h.node ha (hy ▸ y.2)
    · obtain ⟨rfl, -⟩ := attachPt_eq_inl.1 h2
      exact disjoint_left.1 h.discs (SmallDiskStructure.mem_union.2 ⟨y, h1⟩) ha
  · obtain ⟨a, ha, rfl⟩ := hmk q hq
    obtain ⟨q', e, h3⟩ := (mem_image_chartInl D.disk.target).1 hqd
    obtain ⟨rfl, h4⟩ := attachPt_eq_inl.1 e
    exact absurd (h.disc _ ha (D.disk.norm_image.2 h3)) h4

/-- The almost complex structure of the surface satisfies the condition. -/
theorem agreesAt_self (D : DiscAt L) : D.AgreesAt D.β.X.j := ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- **The conditions can be satisfied**: for every surface with finitely many marked points which are not nodal, and every point `x`, there are discs. -/
theorem exists_off {β : MarkedSurface L} (hβ : β.Admissible) (x : β.X.S) : ∃ D : DiscAt L, ∃ h : D.β = β, h ▸ D.x = x ∧ D.Off := by
  obtain ⟨𝒟, h𝒟⟩ := exists_smallDiskStructure β.X (N := fun w => ((({x} : Set β.X.S) \ {w.1})ᶜ) ∩ β.marksᶜ) fun w =>
    inter_mem (((finite_singleton x).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
      (hβ.finite.isClosed.isOpen_compl.mem_nhds fun h => disjoint_left.1 hβ.off_nodes h w.2)
  have hcs : ∀ w, 𝒟.cdisk w 1 ⊆ ((({x} : Set β.X.S) \ {w.1})ᶜ) ∩ β.marksᶜ := fun w q hq => h𝒟 w hq.1
  have hd : Disjoint 𝒟.union β.marks := disjoint_left.2 fun q hq hqm => by
    obtain ⟨w, hw⟩ := SmallDiskStructure.mem_union.1 hq
    exact (hcs w hw).2 hqm
  by_cases h : x ∈ nodalPts β.X
  · exact ⟨⟨β, 𝒟, x, 𝒟.chart ⟨x, h⟩, attachDisk_nodal ⟨x, h⟩⟩, rfl, rfl, fun h1 => absurd h (disjoint_left.1 hβ.off_nodes h1), hd, fun q hq hqd =>
      absurd hq (disjoint_left.1 hd (SmallDiskStructure.mem_union.2 ⟨⟨x, h⟩, (attachDisk_nodal (𝒟 := 𝒟) ⟨x, h⟩).norm_image.1 hqd⟩))⟩
  · have hx𝒟 : x ∉ 𝒟.union := fun hx => by
      obtain ⟨w, hw⟩ := SmallDiskStructure.mem_union.1 hx
      exact (hcs w hw).1 ⟨rfl, fun e => h ((show x = w.1 from e) ▸ w.2)⟩
    set C : Set β.X.S := 𝒟.union ∪ (β.marks \ {x}) with hC
    have hCc : IsClosed C := SmallDiskStructure.isClosed_union.union (hβ.finite.subset sdiff_subset).isClosed
    have hxC : x ∉ C := fun h => h.elim hx𝒟 fun h => h.2 rfl
    obtain ⟨ψ, a1, a2, a3, a4, a5⟩ := exists_unit_chart (k := β.X.j) x (hCc.isOpen_compl.mem_nhds hxC)
    have hs : ψ.symm '' closedBall 0 1 ⊆ Cᶜ := by
      rintro _ ⟨z, hz, rfl⟩
      exact a5 (ψ.map_target (a4 hz))
    refine ⟨⟨β, 𝒟, x, ψ, ⟨⟨a1.smooth, a1.smooth_symm, a1.holo⟩, a2, a3, a4, fun w hw => absurd (hw ▸ w.2) h,
      fun w _ => disjoint_left.2 fun q hq hq' => hs hq' (Or.inl (SmallDiskStructure.mem_union.2 ⟨w, hq⟩)), fun i => i.elim0⟩⟩, rfl, rfl, fun _ => h, hd, fun q hq hqd => ?_⟩
    by_contra hne
    exact hs hqd (Or.inr ⟨hq, hne⟩)

/-- **Removing a chain of spheres.** The surface `D.β` with a chain of `k` spheres at `x`, glued with the constants `c`, has the surface `D.β` glued with the constants `c₀` of
`DropPar` as a stabilization; the marked points on the spheres are forgotten. If `x` belongs to a nodal pair, the constant is the product of the constants of the chain, and if `x` is not nodal (a chain at a free puncture)
the constants of the chain have no influence. -/
theorem exists_stabilizesTo_chain {D : DiscAt L} (hD : D.Off) {j : AlmostComplexStructure E2 D.β.X.S} (hj : D.AgreesAt j) (k : ℕ) (c : PlumbingPar (D.chain k).β.X)
    {c₀ : PlumbingPar D.β.X} (hc : D.DropPar k c c₀) :
    ∃ E, StabilizesTo ((D.chain k).β.glue (D.chain k).𝒟 c (D.chainJ j k) (hj.chain k).1) (D.β.glue D.𝒟 c₀ j hj.1) E := by
  have hoff : ∀ k, (D.chain k).Off := fun k => by
    induction k with
    | zero => exact hD
    | succ k ih => exact ih.next
  induction k with
  | zero =>
    obtain rfl := hc
    exact ⟨_, .iso (MarkedSurface.Iso.refl _)⟩
  | succ k ih =>
    obtain ⟨c', h1, h2⟩ := hc
    obtain ⟨E, hE⟩ := ih c' h2
    obtain ⟨E₁, -, hE₁⟩ := exists_stabilizesTo_glued (D.chain k).disk (hoff k).node (hoff (k + 1)).discs c h1 (hj.chain k).1 (hj.chain k).2 (hj.chain (k + 1)).1
    exact ⟨_, hE₁.trans hE⟩

end DiscAt

/-! ## 4. Discs which are continued through a neck -/

/-- **A disc continued through a trivial cylinder.** On the neck `z w = a`, with `ω = 1 / w`, the coordinate `z e^{g(z)}` is `a · ω e^{g(a ω)}`. -/
theorem discThrough_eq (g : ℂ → ℂ) {a z w : ℂ} (h : z * w = a) (hw : w ≠ 0) : z * Complex.exp (g z) = a * (w⁻¹ * Complex.exp (g (a * w⁻¹))) := by
  have : z = a * w⁻¹ := by rw [← h, mul_inv_cancel_right₀ hw]
  rw [← this, ← mul_assoc, ← this]

/-- **The new coordinate is smooth in the constant, up to the constant `0`**, and in the parameters `v` of the discs. -/
theorem contDiffAt_discThrough {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : V × ℂ → ℂ} {v₀ : V} {a₀ ω₀ : ℂ} (hg : ContDiffAt ℝ ∞ g (v₀, a₀ * ω₀)) :
    ContDiffAt ℝ ∞ (fun p : V × ℂ × ℂ => p.2.2 * Complex.exp (g (p.1, p.2.1 * p.2.2))) (v₀, a₀, ω₀) := by
  have h1 : ContDiffAt ℝ ∞ (fun p : V × ℂ × ℂ => (p.1, p.2.1 * p.2.2)) (v₀, a₀, ω₀) := by fun_prop
  have h2 : ContDiffAt ℝ ∞ (fun p : V × ℂ × ℂ => g (p.1, p.2.1 * p.2.2)) (v₀, a₀, ω₀) := ContDiffAt.comp (v₀, a₀, ω₀) (g := g) hg h1
  exact (contDiffAt_snd.comp _ contDiffAt_snd).mul h2.cexp

end SFT
