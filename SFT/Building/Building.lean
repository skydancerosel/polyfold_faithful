import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import SFT.Building.Area
import SFT.Building.ClassCongr

/-!
# Stable buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Definitions 3.1 to 3.3, in the class
`(3, δ₀)`; the class of the maps: *Polyfold and SFT Notes II* (arXiv 1808.04939), 4.3 and 5.8, HWZ, *Applications of Polyfold
Theory I*, Definitions 1.1 and 1.4. `Q` is a manifold with a stable Hamiltonian structure `(λ, ω)`; neither compactness nor
non-degeneracy is assumed here.

A building is one noded surface with a locally constant function `floor`. Its nodal pairs are the nodes, inside a floor, and the
interface pairs, between two consecutive floors. The punctures are the points of the interface pairs and the free punctures
`neg` on the lowest and `pos` on the highest floor.

* `BuildingData`, `BuildingData.IsBuilding`, **`Building`**.
* `BuildingData.Rel`: two data on one surface which differ by shifts of the floors, and by the values at the punctures;
  **`IsBuilding.congr`**, **`IsBuilding.congr_punct`**.
* **`IsBuilding.integrable`**: the integrals `A(C)` converge.
* **`IsBuilding.end_read`**: the condition at a puncture holds in every holomorphic coordinate and for every parametrization of
  the orbit, up to a rotation.
* `IsBuilding.orbit_eq`, `IsBuilding.top_eq`: the periodic orbits and the height are determined by the map and the floors.

Isomorphisms are in `BuildingIso.lean`.

**How the definitions are read.**

* b1. In Definition 3.1 (2) the punctures are counted among the special points. Counting `M ∪ |D|` only, the finiteness of
  the domains of holomorphic buildings does not hold as we read it: a sphere with three punctures which covers an orbit cylinder has
  area `0`, is not a trivial cylinder, and has no marked or nodal point.
* b2. The condition "`A(C) > 0` or stable" is asked for every component which is not a trivial cylinder. If it is asked for one
  such component only, the finiteness of the automorphism groups does not hold as we read it: a constant sphere without special points may be added.
* b3. `A(C) ≥ 0` for all components, as in the memoir's Definition 1.4 (iii). Without it stability of glued buildings does not
  hold as we read it: areas `-1` and `1` may cancel. For pseudoholomorphic maps it is satisfied.
* b4. "Sphere" is "simply connected", for closed surfaces.
* b5. The angle at an interface pair is part of the object, and `u` has the same limits along the two rays of the angle.
* b6. The shifts `c_i` of a morphism are determined by the isomorphism; they need not vanish for morphisms between different
  objects. For automorphisms they do, see `BuildingAut.lean`.
* b7. The values of `(a, u)` at the punctures have no meaning; `congr_punct`.
* b8. The special points of a trivial cylinder are its two punctures; there are no marked and nodal points on it.
* b9. The homotopy in the definition of a trivial cylinder converges at the punctures, uniformly in the parameter, to
  parametrizations of the orbit. The interval `(-1, 1)` stands for `ℝ`. No orientation of the homeomorphism `g` is asked: it follows
  from the ends, see `CylinderDegree.lean`.
* b10. The orbit at an interface pair is the same on both sides.
* b11. At negative punctures the condition is written in positive polar coordinates, with the sign `ε = -1`.
* b12. Free punctures lie on the lowest and on the highest floor only.
* b13. A building of height one is one with `top = 0`; its map is a class up to one shift.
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

/-! ## 1. Definitions -/

/-- The data of a building on the noded surface `X`; the nodal pairs of `X` are the nodes and the interface pairs. -/
structure BuildingData (H : StableHamiltonian E Q n) (X : NodedSurface) where
  neg : Set X.S
  mark : Set X.S
  pos : Set X.S
  /-- height minus one -/
  top : ℕ
  floor : X.S → ℕ
  orbit : X.S → OrbitsStar H
  a : X.S → ℝ
  u : X.S → Q
  angle : X.S → X.S → Set (E2 × E2)

namespace BuildingData

variable {H : StableHamiltonian E Q n} {X Y Z : NodedSurface}

section Defs

variable (B : BuildingData H X)

/-- `(z, z')` is an interface pair, `z` below `z'`. -/
def IsIface (z z' : X.S) : Prop := s(z, z') ∈ X.nodes ∧ B.floor z' = B.floor z + 1

/-- `{x, y}` is a node inside a floor. -/
def IsNode (x y : X.S) : Prop := s(x, y) ∈ X.nodes ∧ B.floor x = B.floor y

/-- All positive punctures. -/
def posAll : Set X.S := B.pos ∪ {z | ∃ z', B.IsIface z z'}

/-- All negative punctures. -/
def negAll : Set X.S := B.neg ∪ {z' | ∃ z, B.IsIface z z'}

/-- The punctures. -/
def punct : Set X.S := B.posAll ∪ B.negAll

/-- marked points, nodal points, punctures -/
def special : Set X.S := B.neg ∪ B.mark ∪ B.pos ∪ X.nodalPts

/-- `A(C) = ∫_C u*ω`, `C` the component of `x`. -/
def area (x : X.S) : ℝ := X.surfaceIntegral ((connectedComponent x).indicator (pullOm H.om B.u))

/-- The component of `x` with its special points is not stable. -/
def IsUnstable (x : X.S) : Prop :=
  (SimplyConnectedSpace (connectedComponent x) ∧ (B.special ∩ connectedComponent x).ncard ≤ 2) ∨
    ((∀ (y : connectedComponent x) (a b : FundamentalGroup (connectedComponent x) y), a * b = b * a) ∧
      B.special ∩ connectedComponent x = ∅)

/-- The component of `x` is a trivial cylinder: a sphere with one positive puncture `z` and one negative puncture `z'`,
the same orbit at both, no other special point, and `u` is homotopic to `(s, t) ↦ γ(kt)` through maps which converge
uniformly to parametrizations of the orbit at the punctures. The interval `(-1, 1)` stands for `ℝ`. -/
def IsTrivialCyl (x : X.S) : Prop :=
  SimplyConnectedSpace (connectedComponent x) ∧
  ∃ z ∈ B.posAll, ∃ z' ∈ B.negAll, z ≠ z' ∧ B.special ∩ connectedComponent x = {z, z'} ∧
    B.orbit z = B.orbit z' ∧ ∃ P : orbits H, B.orbit z = some P ∧ ∃ γ ∈ P.1.reps,
    ∃ (g : (Ioo (-1 : ℝ) 1 × AddCircle (1 : ℝ)) ≃ₜ ↥(connectedComponent x \ {z, z'}))
      (h : ℝ × ℝ × AddCircle (1 : ℝ) → Q) (θ θ' : ℝ → AddCircle (1 : ℝ)),
      Tendsto (fun p => (g p : X.S)) (comap (fun p => (p.1 : ℝ)) (𝓝[<] 1)) (𝓝 z) ∧
      Tendsto (fun p => (g p : X.S)) (comap (fun p => (p.1 : ℝ)) (𝓝[>] (-1))) (𝓝 z') ∧
      ContinuousOn h (Icc 0 1 ×ˢ Icc (-1) 1 ×ˢ univ) ∧
      (∀ p, h (0, p.1, p.2) = B.u (g p)) ∧
      (∀ p : Ioo (-1 : ℝ) 1 × AddCircle (1 : ℝ), h (1, p.1, p.2) = γ.1 (P.1.k • p.2)) ∧
      ∀ τ ∈ Icc (0 : ℝ) 1, ∀ t, h (τ, 1, t) = γ.1 (P.1.k • t + θ τ) ∧ h (τ, -1, t) = γ.1 (P.1.k • t + θ' τ)

/-- **Stable buildings**, Fish–Hofer, Lectures, Definitions 3.1 and 3.2. -/
structure IsBuilding (k : ℕ) (δ : OrbitsStar H → ℝ) : Prop where
  finite_neg : B.neg.Finite
  finite_mark : B.mark.Finite
  finite_pos : B.pos.Finite
  neg_mark : Disjoint B.neg B.mark
  neg_pos : Disjoint B.neg B.pos
  mark_pos : Disjoint B.mark B.pos
  free_nodal : Disjoint (B.neg ∪ B.mark ∪ B.pos) X.nodalPts
  floor_const : IsLocallyConstant B.floor
  floor_le : ∀ x, B.floor x ≤ B.top
  floor_node : ∀ x y, s(x, y) ∈ X.nodes → B.floor x = B.floor y ∨ B.IsIface x y ∨ B.IsIface y x
  floor_neg : ∀ x ∈ B.neg, B.floor x = 0
  floor_pos : ∀ x ∈ B.pos, B.floor x = B.top
  orbit_none : ∀ x, B.orbit x = none ↔ x ∉ B.punct
  orbit_iface : ∀ z z', B.IsIface z z' → B.orbit z = B.orbit z'
  continuousOn_a : ContinuousOn B.a B.punctᶜ
  continuousOn_u : ContinuousOn B.u B.punctᶜ
  regular : ∀ x, x ∉ B.punct → x ∉ X.nodalPts → X.IsHlocNear (F := ℝ) k B.a x ∧ X.IsHlocNear (F := E) k B.u x
  nodal : ∀ x y, B.IsNode x y → X.IsClassNear (F := ℝ) k (δ none) B.a x ∧ X.IsClassNear (F := E) k (δ none) B.u x ∧
    B.a x = B.a y ∧ B.u x = B.u y
  end_pos : ∀ z ∈ B.posAll, ∀ P, B.orbit z = some P → X.HasEnd k (δ (some P)) 1 P.1 B.a B.u z
  end_neg : ∀ z ∈ B.negAll, ∀ P, B.orbit z = some P → X.HasEnd k (δ (some P)) (-1) P.1 B.a B.u z
  angle_iface : ∀ z z', B.IsIface z z' → X.IsAngle z z' (B.angle z z')
  angle_empty : ∀ z z', ¬ B.IsIface z z' → B.angle z z' = ∅
  angle_match : ∀ z z', ∀ v ∈ B.angle z z', ∃ q, X.IsDirLimit B.u z v.1 q ∧ X.IsDirLimit B.u z' v.2 q
  area_nonneg : ∀ x, 0 ≤ B.area x
  stable : ∀ x, ¬ B.IsTrivialCyl x → B.IsUnstable x → 0 < B.area x
  nontrivial : ∀ i ≤ B.top, ∃ x, B.floor x = i ∧ ¬ B.IsTrivialCyl x

end Defs

/-! ## 2. Points and neighbourhoods -/

section Points

variable {B : BuildingData H X} {k : ℕ} {δ : OrbitsStar H → ℝ}

theorem IsIface.mem_nodalPts {z z' : X.S} (h : B.IsIface z z') : z ∈ X.nodalPts ∧ z' ∈ X.nodalPts :=
  ⟨⟨_, h.1, Sym2.mem_mk_left _ _⟩, ⟨_, h.1, Sym2.mem_mk_right _ _⟩⟩

theorem punct_subset_special : B.punct ⊆ B.special := by
  rintro z ((h | ⟨z', h⟩) | (h | ⟨z', h⟩))
  · exact Or.inl (Or.inr h)
  · exact Or.inr h.mem_nodalPts.1
  · exact Or.inl (Or.inl (Or.inl h))
  · exact Or.inr h.mem_nodalPts.2

theorem _root_.SFT.NodedSurface.finite_nodalPts (X : NodedSurface) : X.nodalPts.Finite := by
  have : X.nodalPts = ⋃ p ∈ X.nodes, {x | x ∈ p} := by ext x; simp [NodedSurface.nodalPts]
  rw [this]
  refine X.finite_nodes.biUnion fun p _ => ?_
  induction p using Sym2.inductionOn with
  | _ a b =>
    refine (Set.toFinite {a, b}).subset fun x hx => ?_
    simpa using hx

theorem IsBuilding.finite_special (h : B.IsBuilding k δ) : B.special.Finite :=
  ((h.finite_neg.union h.finite_mark).union h.finite_pos).union X.finite_nodalPts

theorem IsBuilding.finite_punct (h : B.IsBuilding k δ) : B.punct.Finite := h.finite_special.subset punct_subset_special

/-- Near `x`, off `x`, there are no punctures and nodal points, and the floor is that of `x`. -/
theorem IsBuilding.eventually_punct (h : B.IsBuilding k δ) (x : X.S) :
    ∀ᶠ y in 𝓝[≠] x, y ∉ B.punct ∧ y ∉ X.nodalPts ∧ B.floor y = B.floor x := by
  have h1 : (B.special \ {x}).Finite := h.finite_special.subset sdiff_subset
  have h2 : ∀ᶠ y in 𝓝 x, y ∉ B.special \ {x} := h1.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [nhdsWithin_le_nhds h2, nhdsWithin_le_nhds ((IsLocallyConstant.iff_eventually_eq _).1 h.floor_const x),
    self_mem_nhdsWithin] with y h3 h4 h5
  exact ⟨fun hy => h3 ⟨punct_subset_special hy, h5⟩, fun hy => h3 ⟨Or.inr hy, h5⟩, h4⟩

theorem IsBuilding.eventually_nhds (h : B.IsBuilding k δ) {x : X.S} (hx : x ∉ B.punct) :
    ∀ᶠ y in 𝓝 x, y ∉ B.punct ∧ B.floor y = B.floor x :=
  Filter.Eventually.and (h.finite_punct.isClosed.isOpen_compl.mem_nhds hx) ((IsLocallyConstant.iff_eventually_eq _).1 h.floor_const x)

theorem IsBuilding.continuousAt (h : B.IsBuilding k δ) {x : X.S} (hx : x ∉ B.punct) :
    ContinuousAt B.a x ∧ ContinuousAt B.u x :=
  ⟨h.continuousOn_a.continuousAt (h.finite_punct.isClosed.isOpen_compl.mem_nhds hx),
    h.continuousOn_u.continuousAt (h.finite_punct.isClosed.isOpen_compl.mem_nhds hx)⟩

theorem IsBuilding.exists_orbit (h : B.IsBuilding k δ) {z : X.S} (hz : z ∈ B.punct) : ∃ P, B.orbit z = some P := by
  rcases ho : B.orbit z with _ | P
  · exact absurd hz ((h.orbit_none z).1 ho)
  · exact ⟨P, rfl⟩

/-- A nodal point which is not a puncture belongs to a node. -/
theorem IsBuilding.exists_isNode (h : B.IsBuilding k δ) {x : X.S} (hx : x ∉ B.punct) (hn : x ∈ X.nodalPts) :
    ∃ y, B.IsNode x y := by
  obtain ⟨p, hp, hxp⟩ := hn
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hxp
  rcases h.floor_node x y hp with h1 | h1 | h1
  · exact ⟨y, hp, h1⟩
  · exact absurd (Or.inl (Or.inr ⟨y, h1⟩)) hx
  · exact absurd (Or.inr (Or.inr ⟨y, h1⟩)) hx

/-- `u` is `C¹` off the special points. -/
theorem IsBuilding.contMDiffAt_u (h : B.IsBuilding k δ) (hk : 3 ≤ k) {x : X.S} (hx : x ∉ B.punct) (hn : x ∉ X.nodalPts) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 B.u x :=
  NodedSurface.contMDiffAt_of_isHlocNear hk ((h.eventually_nhds hx).mono fun _ hy => (h.continuousAt hy.1).2)
    (h.regular x hx hn).2

/-- `a` is `C¹` off the special points. -/
theorem IsBuilding.contMDiffAt_a (h : B.IsBuilding k δ) (hk : 3 ≤ k) {x : X.S} (hx : x ∉ B.punct) (hn : x ∉ X.nodalPts) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) 1 B.a x :=
  NodedSurface.contMDiffAt_of_isHlocNear hk ((h.eventually_nhds hx).mono fun _ hy => (h.continuousAt hy.1).1)
    (h.regular x hx hn).1

/-- The integrals converge as soon as `u` has the local classes; stability plays no role. -/
theorem integrable_of_local [T2Space Q] {B : BuildingData H X} (hk : 3 ≤ k) (hfin : B.punct.Finite)
    (hc : ∀ x, x ∉ B.punct → ContinuousAt B.a x ∧ ContinuousAt B.u x)
    (hreg : ∀ x, x ∉ B.punct → x ∉ X.nodalPts → X.IsHlocNear (F := E) k B.u x)
    (hnode : ∀ x, x ∉ B.punct → x ∈ X.nodalPts → ∃ d, 0 < d ∧ X.IsClassNear (F := E) k d B.u x)
    (hend : ∀ x ∈ B.punct, ∃ (ε d : ℝ) (P : PeriodicOrbit E Q), IsEndSign ε ∧ 0 < d ∧ X.HasEnd k d ε P B.a B.u x) :
    X.Integrable (pullOm H.om B.u) := by
  have h1 : ∀ x, x ∉ B.punct → x ∉ X.nodalPts → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 B.u x := fun x hx hn =>
    NodedSurface.contMDiffAt_of_isHlocNear hk
      (Filter.mem_of_superset (hfin.isClosed.isOpen_compl.mem_nhds hx) fun y hy => (hc y hy).2) (hreg x hx hn)
  have hev : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ B.punct ∧ y ∉ X.nodalPts := fun x => by
    have h2 : ((B.punct ∪ X.nodalPts) \ {x}).Finite := (hfin.union X.finite_nodalPts).subset sdiff_subset
    filter_upwards [nhdsWithin_le_nhds (h2.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl), self_mem_nhdsWithin] with y h3 h5
    exact ⟨fun hy => h3 ⟨Or.inl hy, h5⟩, fun hy => h3 ⟨Or.inr hy, h5⟩⟩
  refine integrable_of_densBd fun x => ?_
  have hu : ∀ᶠ y in 𝓝[≠] x, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) 1 B.u y := (hev x).mono fun y hy => h1 y hy.1 hy.2
  by_cases hx : x ∈ B.punct
  · obtain ⟨ε, d, P, hε, hd, h2⟩ := hend x hx
    exact NodedSurface.densBd_end H.smooth_om hε hk hd ((hev x).mono fun y hy => (hc y hy.1).1) hu h2
  · by_cases hn : x ∈ X.nodalPts
    · obtain ⟨d, hd, h2⟩ := hnode x hx hn
      exact NodedSurface.densBd_class H.smooth_om hk hd (hc x hx).2 hu h2
    · exact NodedSurface.densBd_smooth H.smooth_om (h1 x hx hn)

/-- **The integrals `A(C)` converge**: the densities of `u*ω` are integrable. -/
theorem IsBuilding.integrable [T2Space Q] (h : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) :
    X.Integrable (pullOm H.om B.u) := by
  refine integrable_of_local hk h.finite_punct (fun x => h.continuousAt) (fun x hx hn => (h.regular x hx hn).2)
    (fun x hx hn => ?_) fun x hx => ?_
  · obtain ⟨y, hy⟩ := h.exists_isNode hx hn
    exact ⟨_, hδ none, (h.nodal x y hy).2.1⟩
  · obtain ⟨P, hP⟩ := h.exists_orbit hx
    rcases hx with hx | hx
    · exact ⟨1, _, P.1, Or.inl rfl, hδ _, h.end_pos x hx P hP⟩
    · exact ⟨-1, _, P.1, Or.inr rfl, hδ _, h.end_neg x hx P hP⟩

/-- **The condition at a puncture does not depend on the holomorphic coordinate, nor on the representative of the loop**: it
holds in every coordinate `φ`, with a rotation of any given parametrization `γ₀` of the orbit. -/
theorem IsBuilding.end_read (h : B.IsBuilding k δ) (hk : 2 ≤ k) (hδ : ∀ o, 0 ≤ δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) {z : X.S}
    {P : orbits H} (hP : B.orbit z = some P) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ z) {γ₀ : EmbeddedLoop E Q}
    (hγ₀ : γ₀ ∈ P.1.reps) :
    (z ∈ B.posAll → ∃ (c : ℝ) (θ : AddCircle (1 : ℝ)), X.EndRep k (δ (some P)) 1 P.1 B.a B.u φ c (loopRot γ₀ θ)) ∧
      (z ∈ B.negAll → ∃ (c : ℝ) (θ : AddCircle (1 : ℝ)), X.EndRep k (δ (some P)) (-1) P.1 B.a B.u φ c (loopRot γ₀ θ)) := by
  have ha : ∀ᶠ y in 𝓝[≠] z, ContinuousAt B.a y ∧ ContinuousAt B.u y :=
    (h.eventually_punct z).mono fun y hy => h.continuousAt hy.1
  have key : ∀ ε, IsEndSign ε → X.HasEnd k (δ (some P)) ε P.1 B.a B.u z →
      ∃ (c : ℝ) (θ : AddCircle (1 : ℝ)), X.EndRep k (δ (some P)) ε P.1 B.a B.u φ c (loopRot γ₀ θ) := fun ε hε he => by
    obtain ⟨c, γ, hγ, h1⟩ := he.read hε hk (hδ _) (hδ' _) (ha.mono fun _ h => h.1) (ha.mono fun _ h => h.2) hφ
    obtain ⟨θ, rfl⟩ := exists_loopRot hγ₀ hγ
    exact ⟨c, θ, h1⟩
  exact ⟨fun hz => key 1 (Or.inl rfl) (h.end_pos z hz P hP), fun hz => key (-1) (Or.inr rfl) (h.end_neg z hz P hP)⟩

end Points

/-! ## 3. Shifts of the floors, and the values at the punctures -/

section Relation

/-- `B'` arises from `B` by shifts of the `ℝ`-component on the floors, and by changing `(a, u)` at the punctures. -/
structure Rel (B B' : BuildingData H X) : Prop where
  neg : B'.neg = B.neg
  mark : B'.mark = B.mark
  pos : B'.pos = B.pos
  floor : B'.floor = B.floor
  angle : B'.angle = B.angle
  comm_u : ∀ x, x ∉ B.punct → B'.u x = B.u x
  comm_a : ∃ c : ℕ → ℝ, ∀ x, x ∉ B.punct → B'.a x = B.a x + c (B.floor x)

variable {B B' B'' : BuildingData H X} {k : ℕ} {δ : OrbitsStar H → ℝ}

namespace Rel

theorem isIface (r : Rel B B') : B'.IsIface = B.IsIface := by funext z z'; simp only [IsIface, r.floor]
theorem isNode (r : Rel B B') : B'.IsNode = B.IsNode := by funext x y; simp only [IsNode, r.floor]
theorem posAll (r : Rel B B') : B'.posAll = B.posAll := by simp only [BuildingData.posAll, r.isIface, r.pos]
theorem negAll (r : Rel B B') : B'.negAll = B.negAll := by simp only [BuildingData.negAll, r.isIface, r.neg]
theorem punct (r : Rel B B') : B'.punct = B.punct := by simp only [BuildingData.punct, r.posAll, r.negAll]
theorem special (r : Rel B B') : B'.special = B.special := by simp only [BuildingData.special, r.neg, r.mark, r.pos]

theorem refl (B : BuildingData H X) : Rel B B := ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, 0, fun _ _ => by simp⟩

theorem symm (r : Rel B B') : Rel B' B := by
  obtain ⟨c, hc⟩ := r.comm_a
  refine ⟨r.neg.symm, r.mark.symm, r.pos.symm, r.floor.symm, r.angle.symm, fun x hx => ?_, fun i => -c i, fun x hx => ?_⟩
  · rw [r.comm_u x (by rwa [r.punct] at hx)]
  · rw [hc x (by rwa [r.punct] at hx), r.floor]; ring

theorem trans (r : Rel B B') (r' : Rel B' B'') : Rel B B'' := by
  obtain ⟨c, hc⟩ := r.comm_a
  obtain ⟨c', hc'⟩ := r'.comm_a
  refine ⟨r'.neg.trans r.neg, r'.mark.trans r.mark, r'.pos.trans r.pos, r'.floor.trans r.floor, r'.angle.trans r.angle,
    fun x hx => ?_, fun i => c i + c' i, fun x hx => ?_⟩
  · rw [r'.comm_u x (by rwa [r.punct]), r.comm_u x hx]
  · rw [hc' x (by rwa [r.punct]), hc x hx, r.floor]; ring

theorem isUnstable (r : Rel B B') (x : X.S) : B'.IsUnstable x ↔ B.IsUnstable x := by
  simp only [IsUnstable, r.special]

theorem area (r : Rel B B') (hB : B.punct.Finite) (x : X.S) : B'.area x = B.area x := by
  refine surfaceIntegral_congr hB fun y hy => ?_
  have h : pullOm H.om B'.u y = pullOm H.om B.u y := by
    refine pullOm_congr ?_
    filter_upwards [hB.isClosed.isOpen_compl.mem_nhds hy] with z hz using r.comm_u z hz
  by_cases hyC : y ∈ connectedComponent x
  · rw [indicator_of_mem hyC, indicator_of_mem hyC, h]
  · rw [indicator_of_notMem hyC, indicator_of_notMem hyC]

theorem isTrivialCyl_of (r : Rel B B') (ho : B'.orbit = B.orbit) {x : X.S} (h : B.IsTrivialCyl x) : B'.IsTrivialCyl x := by
  obtain ⟨h0, z, hz, z', hz', h1, h2, h3, P, h4, γ, hγ, g, hh, θ, θ', c1, c2, c3, c4, c5, c6⟩ := h
  refine ⟨h0, z, by rwa [r.posAll], z', by rwa [r.negAll], h1, by rwa [r.special], by rwa [ho], P, by rwa [ho], γ, hγ, g, hh,
    θ, θ', c1, c2, c3, fun p => ?_, c5, c6⟩
  rw [c4, r.comm_u]
  intro hp
  have h5 : (g p : X.S) ∈ ({z, z'} : Set X.S) := h2.subset ⟨punct_subset_special hp, (g p).2.1⟩
  exact (g p).2.2 h5

theorem isTrivialCyl (r : Rel B B') (ho : B'.orbit = B.orbit) (x : X.S) : B'.IsTrivialCyl x ↔ B.IsTrivialCyl x :=
  ⟨r.symm.isTrivialCyl_of ho.symm, r.isTrivialCyl_of ho⟩

end Rel

/-- **Shifts of the floors, and other values at the punctures, give a building.** -/
theorem IsBuilding.congr (h : B.IsBuilding k δ) (hδ : ∀ o, 0 ≤ δ o) (r : Rel B B') (ho : B'.orbit = B.orbit)
    (ht : B'.top = B.top) : B'.IsBuilding k δ := by
  obtain ⟨c, hc⟩ := r.comm_a
  -- the maps near a puncture and near another point
  have hp : ∀ x, (∀ᶠ y in 𝓝[≠] x, B'.a y = B.a y + c (B.floor x)) ∧ ∀ᶠ y in 𝓝[≠] x, B'.u y = B.u y := fun x =>
    ⟨(h.eventually_punct x).mono fun y hy => by rw [hc y hy.1, hy.2.2],
      (h.eventually_punct x).mono fun y hy => r.comm_u y hy.1⟩
  have hn : ∀ x, x ∉ B.punct → (∀ᶠ y in 𝓝 x, B'.a y = B.a y + c (B.floor x)) ∧ ∀ᶠ y in 𝓝 x, B'.u y = B.u y := fun x hx =>
    ⟨(h.eventually_nhds hx).mono fun y hy => by rw [hc y hy.1, hy.2],
      (h.eventually_nhds hx).mono fun y hy => r.comm_u y hy.1⟩
  have hca : ∀ x, x ∉ B.punct → ∀ᶠ y in 𝓝 x, ContinuousAt B.a y ∧ ContinuousAt B.u y := fun x hx =>
    (h.eventually_nhds hx).mono fun y hy => h.continuousAt hy.1
  have hnode : ∀ x y, B.IsNode x y → x ∉ B.punct := fun x y hxy hx => by
    have hxn : x ∈ X.nodalPts := ⟨_, hxy.1, Sym2.mem_mk_left _ _⟩
    have huniq : ∀ z, s(x, z) ∈ X.nodes → z = y := fun z hz => by
      have := X.disjoint _ hz _ hxy.1 x (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
      exact Sym2.congr_right.1 this
    have hfree : x ∉ B.neg ∪ B.mark ∪ B.pos := fun h' => disjoint_left.1 h.free_nodal h' hxn
    rcases hx with (hx | ⟨z, hz⟩) | (hx | ⟨z, hz⟩)
    · exact hfree (Or.inr hx)
    · have := hz.2; rw [huniq z hz.1, hxy.2] at this; omega
    · exact hfree (Or.inl (Or.inl hx))
    · have h1 := hz.2
      rw [huniq z (by rw [Sym2.eq_swap]; exact hz.1), hxy.2] at h1; omega
  constructor
  case finite_neg => rw [r.neg]; exact h.finite_neg
  case finite_mark => rw [r.mark]; exact h.finite_mark
  case finite_pos => rw [r.pos]; exact h.finite_pos
  case neg_mark => rw [r.neg, r.mark]; exact h.neg_mark
  case neg_pos => rw [r.neg, r.pos]; exact h.neg_pos
  case mark_pos => rw [r.mark, r.pos]; exact h.mark_pos
  case free_nodal => rw [r.neg, r.mark, r.pos]; exact h.free_nodal
  case floor_const => rw [r.floor]; exact h.floor_const
  case floor_le => rw [r.floor, ht]; exact h.floor_le
  case floor_node => rw [r.floor, r.isIface]; exact h.floor_node
  case floor_neg => rw [r.floor, r.neg]; exact h.floor_neg
  case floor_pos => rw [r.floor, r.pos, ht]; exact h.floor_pos
  case orbit_none => rw [ho, r.punct]; exact h.orbit_none
  case orbit_iface => rw [ho, r.isIface]; exact h.orbit_iface
  case continuousOn_a =>
    rw [r.punct]
    exact fun x hx => (((h.continuousAt hx).1.add continuousAt_const).congr
      (EventuallyEq.symm (hn x hx).1)).continuousWithinAt
  case continuousOn_u =>
    rw [r.punct]
    exact fun x hx => ((h.continuousAt hx).2.congr (EventuallyEq.symm (hn x hx).2)).continuousWithinAt
  case regular =>
    intro x hx hxn
    rw [r.punct] at hx
    obtain ⟨h1, h2⟩ := h.regular x hx hxn
    refine ⟨?_, h2.congr_near ((hca x hx).mono fun _ h => h.2) (hn x hx).2⟩
    exact (h1.add_const ((hca x hx).mono fun _ h => h.1) _).congr_near
      ((hca x hx).mono fun _ h => h.1.add continuousAt_const) (hn x hx).1
  case nodal =>
    intro x y hxy
    rw [r.isNode] at hxy
    have hx := hnode x y hxy
    have hy := hnode y x ⟨by rw [Sym2.eq_swap]; exact hxy.1, hxy.2.symm⟩
    obtain ⟨h1, h2, h3, h4⟩ := h.nodal x y hxy
    refine ⟨(h1.add_const _).congr_near (hδ _) (hn x hx).1, h2.congr_near (hδ _) (hn x hx).2, ?_, ?_⟩
    · rw [hc x hx, hc y hy, h3, hxy.2]
    · rw [r.comm_u x hx, r.comm_u y hy, h4]
  case end_pos =>
    intro z hz P hP
    rw [r.posAll] at hz; rw [ho] at hP
    exact (h.end_pos z hz P hP).congr_shift (hδ _) _ (hp z).1 (hp z).2
  case end_neg =>
    intro z hz P hP
    rw [r.negAll] at hz; rw [ho] at hP
    exact (h.end_neg z hz P hP).congr_shift (hδ _) _ (hp z).1 (hp z).2
  case angle_iface => rw [r.isIface, r.angle]; exact h.angle_iface
  case angle_empty => rw [r.isIface, r.angle]; exact h.angle_empty
  case angle_match =>
    intro z z' v hv
    rw [r.angle] at hv
    obtain ⟨q, h1, h2⟩ := h.angle_match z z' v hv
    exact ⟨q, h1.congr_near (hp z).2, h2.congr_near (hp z').2⟩
  case area_nonneg => intro x; rw [r.area h.finite_punct]; exact h.area_nonneg x
  case stable =>
    intro x h1 h2
    rw [r.area h.finite_punct]
    exact h.stable x (fun h3 => h1 ((r.isTrivialCyl ho x).2 h3)) ((r.isUnstable x).1 h2)
  case nontrivial =>
    intro i hi
    rw [ht] at hi
    obtain ⟨x, hx, h1⟩ := h.nontrivial i hi
    exact ⟨x, by rw [r.floor]; exact hx, fun h2 => h1 ((r.isTrivialCyl ho x).1 h2)⟩

/-- **The values of `(a, u)` at the punctures have no meaning**, and the floors may be shifted. -/
theorem IsBuilding.congr_punct (h : B.IsBuilding k δ) (hδ : ∀ o, 0 ≤ δ o) {a' : X.S → ℝ} {u' : X.S → Q} (c : ℕ → ℝ)
    (ha : ∀ x, x ∉ B.punct → a' x = B.a x + c (B.floor x)) (hu : ∀ x, x ∉ B.punct → u' x = B.u x) :
    BuildingData.IsBuilding { B with a := a', u := u' } k δ :=
  h.congr hδ ⟨rfl, rfl, rfl, rfl, rfl, hu, c, ha⟩ rfl rfl

/-- **The height is determined by the floors.** -/
theorem IsBuilding.top_eq (h : B.IsBuilding k δ) (h' : B'.IsBuilding k δ) (r : Rel B B') : B'.top = B.top := by
  have key : ∀ {B B' : BuildingData H X}, B.IsBuilding k δ → B'.IsBuilding k δ → Rel B B' → B'.top ≤ B.top :=
    fun {B B'} h h' r => by
      obtain ⟨x, hx, -⟩ := h'.nontrivial _ le_rfl
      rw [← hx, r.floor]
      exact h.floor_le x
  exact le_antisymm (key h h' r) (key h' h r.symm)

/-- **The periodic orbits are determined by the map.** -/
theorem IsBuilding.orbit_eq [T2Space Q] (h : B.IsBuilding k δ) (h' : B'.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 ≤ δ o)
    (hδ' : ∀ o, δ o < 2 * Real.pi) (r : Rel B B') : B'.orbit = B.orbit := by
  funext x
  by_cases hx : x ∈ B.punct
  · obtain ⟨P, hP⟩ := h.exists_orbit hx
    obtain ⟨P', hP'⟩ := h'.exists_orbit (z := x) (by rwa [r.punct])
    obtain ⟨c, hc⟩ := r.symm.comm_a
    have hev := h'.eventually_punct x
    have hcont : ∀ᶠ y in 𝓝[≠] x, ContinuousAt B.a y ∧ ContinuousAt B.u y :=
      (h.eventually_punct x).mono fun y hy => h.continuousAt hy.1
    have key : ∀ ε, IsEndSign ε → X.HasEnd k (δ (some P)) ε P.1 B.a B.u x → X.HasEnd k (δ (some P')) ε P'.1 B'.a B'.u x →
        P = P' := fun ε hε h1 h2 => by
      have h3 : X.HasEnd k (δ (some P')) ε P'.1 B.a B.u x := h2.congr_shift (hδ _) (c (B'.floor x))
        (hev.mono fun y hy => by rw [hc y hy.1, hy.2.2]) (hev.mono fun y hy => r.symm.comm_u y hy.1)
      exact Subtype.ext (h1.unique hk (hδ _) (hδ' _) (hδ _) (hδ' _) hε hε (hcont.mono fun _ h => h.1)
        (hcont.mono fun _ h => h.2) h3).2
    rw [hP, hP']
    rcases hx with hx | hx
    · rw [key 1 (Or.inl rfl) (h.end_pos x hx P hP) (h'.end_pos x (by rwa [r.posAll]) P' hP')]
    · rw [key (-1) (Or.inr rfl) (h.end_neg x hx P hP) (h'.end_neg x (by rwa [r.negAll]) P' hP')]
  · rw [(h.orbit_none x).2 hx, (h'.orbit_none x).2 (by rwa [r.punct])]

end Relation

end BuildingData

/-- **Stable buildings of class `(k, δ)`** over `(Q, λ, ω)`. -/
structure Building (H : StableHamiltonian E Q n) (k : ℕ) (δ : OrbitsStar H → ℝ) where
  dom : NodedSurface
  data : BuildingData H dom
  isBuilding : data.IsBuilding k δ

end SFT
