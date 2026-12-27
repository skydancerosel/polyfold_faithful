import SFT.Building.PiecesAgree

/-!
# Parts of a stable building: floors, ranges of floors, pieces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4: a building `α = (α₀, b̂₁, α₁, …, b̂_d, α_d)` is taken apart into its floors, or into the part below
and the part above an interface; and a floor is the disjoint union of its connected pieces.

* **`BuildingData.IsPart B W l h`**: `W` is an open and closed set of points on the floors `l, …, h` which contains with a point of a node also the other one; a puncture in `W` without partner in `W` lies on the
  floor `l` if it is negative, and on the floor `h` if it is positive; every floor `l, …, h` has in `W` a component which is not a trivial cylinder.
* **`BuildingData.restrict`**, `agree_restrict`, **`Building.restrict`**: the part is a stable building. The punctures on interfaces which leave `W` become free punctures.
* `Part l`: the category of the pairs of a building and a part with lowest floor `l`; the morphisms are the isomorphisms which map one part onto the other. **`restrictFunctor`**.
* `isPart_lower`, `isPart_upper`, **`lowerFunctor m`**, **`upperFunctor m`**: the floors `≤ m` and `> m`.
* `BuildingData.inner`, `floor_eq_of_pieceOf`, **`isPart_piece`**: the pieces. A piece is a class of components connected by nodes inside a floor. A point which lies in no such part lies on a trivial cylinder.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-- The open and closed part `W` of a surface. -/
abbrev NodedSurface.clopen (X : NodedSurface) {W : Set X.S} (hW : IsClopen W) : NodedSurface := X.part ⟨W, hW.2⟩ hW.1

/-- The inclusion. -/
abbrev NodedSurface.incl (X : NodedSurface) {W : Set X.S} (hW : IsClopen W) : (X.clopen hW).S → X.S := NodedSurface.pval (X := X) (U := ⟨W, hW.2⟩) hW.1

theorem NodedSurface.range_incl (X : NodedSurface) {W : Set X.S} (hW : IsClopen W) : range (X.incl hW) = W := Subtype.range_val

theorem NodedSurface.incl_mem (X : NodedSurface) {W : Set X.S} (hW : IsClopen W) (y : (X.clopen hW).S) : X.incl hW y ∈ W := Subtype.property (p := (· ∈ W)) y

theorem NodedSurface.isEmb_incl (X : NodedSurface) {W : Set X.S} (hW : IsClopen W) : NodedSurface.IsEmb (X := X) (Y := X.clopen hW) (X.incl hW) :=
  NodedSurface.isEmb_pval _ hW.1

namespace BuildingData

variable {X : NodedSurface}

/-! ## 1. Parts -/

/-- **A part of a building**, with the floors `l, …, h`. -/
structure IsPart (B : BuildingData H X) (W : Set X.S) (l h : ℕ) : Prop where
  clopen : IsClopen W
  node : ∀ x y, B.IsNode x y → x ∈ W → y ∈ W
  le : l ≤ h
  floor_ge : ∀ x ∈ W, l ≤ B.floor x
  floor_le : ∀ x ∈ W, B.floor x ≤ h
  neg : ∀ z ∈ W, z ∈ B.negAll → (∀ w, B.IsIface w z → w ∉ W) → B.floor z = l
  pos : ∀ z ∈ W, z ∈ B.posAll → (∀ w, B.IsIface z w → w ∉ W) → B.floor z = h
  nontrivial : ∀ i, l ≤ i → i ≤ h → ∃ x ∈ W, B.floor x = i ∧ ¬ B.IsTrivialCyl x

/-- **The data on the part `W`**, with the floors `l, …, h`. The punctures on interfaces without partner in `W` are free punctures. -/
def restrict (B : BuildingData H X) {W : Set X.S} (hW : IsClopen W) (l h : ℕ) : BuildingData H (X.clopen hW) where
  neg := {y | X.incl hW y ∈ B.negAll ∧ ∀ w, B.IsIface w (X.incl hW y) → w ∉ W}
  mark := {y | X.incl hW y ∈ B.mark}
  pos := {y | X.incl hW y ∈ B.posAll ∧ ∀ w, B.IsIface (X.incl hW y) w → w ∉ W}
  top := h - l
  floor y := B.floor (X.incl hW y) - l
  orbit y := B.orbit (X.incl hW y)
  a y := B.a (X.incl hW y)
  u y := B.u (X.incl hW y)
  angle y y' := B.angle (X.incl hW y) (X.incl hW y')

theorem IsBuilding.notMem_punct {B : BuildingData H X} {k : ℕ} {δ : OrbitsStar H → ℝ} (h : B.IsBuilding k δ) {x y : X.S} (hxy : B.IsNode x y) : x ∉ B.punct := by
  rintro ((hx | ⟨z, hz⟩) | (hx | ⟨z, hz⟩))
  · exact disjoint_left.1 h.free_nodal (Or.inr hx) ⟨_, hxy.1, Sym2.mem_mk_left _ _⟩
  · have h1 := hz.2
    rw [← eq_of_nodes hxy.1 hz.1, hxy.2] at h1; omega
  · exact disjoint_left.1 h.free_nodal (Or.inl (Or.inl hx)) ⟨_, hxy.1, Sym2.mem_mk_left _ _⟩
  · have h1 := hz.2
    have h2 : y = z := eq_of_nodes hxy.1 (by rw [Sym2.eq_swap]; exact hz.1)
    rw [← h2, hxy.2] at h1; omega

section Restrict

variable {B : BuildingData H X} {W : Set X.S} {l h : ℕ} {k : ℕ} {δ : OrbitsStar H → ℝ}

/-- The data on a part agree with the given data. -/
theorem IsPart.agree (hp : B.IsPart W l h) : Agree (X.incl hp.clopen) (B.restrict hp.clopen l h) B l := by
  have hfl : ∀ y, B.floor (X.incl hp.clopen y) = (B.restrict hp.clopen l h).floor y + l := fun y =>
    (Nat.sub_add_cancel (hp.floor_ge _ (X.incl_mem hp.clopen y))).symm
  have hif : ∀ y y', B.IsIface (X.incl hp.clopen y) (X.incl hp.clopen y') → (B.restrict hp.clopen l h).IsIface y y' := fun y y' h1 =>
    ⟨h1.1, by have := h1.2; rw [hfl, hfl] at this; omega⟩
  have hif' : ∀ y y', (B.restrict hp.clopen l h).IsIface y y' → B.IsIface (X.incl hp.clopen y) (X.incl hp.clopen y') := fun y y' h1 =>
    ⟨h1.1, by rw [hfl, hfl, h1.2]; omega⟩
  have hin : ∀ w ∈ W, ∃ y, X.incl hp.clopen y = w := fun w hw => by exact (X.range_incl hp.clopen).superset hw
  refine ⟨X.isEmb_incl hp.clopen, hfl, fun _ _ => Iff.rfl, fun y x hx => ?_, fun _ => Iff.rfl, fun y => ⟨fun h1 => ?_, ?_⟩, fun y => ⟨fun h1 => ?_, ?_⟩, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun y y' => ?_⟩
  · rw [X.range_incl]; exact hp.node _ x hx (X.incl_mem hp.clopen y)
  · by_cases h2 : ∀ w, B.IsIface (X.incl hp.clopen y) w → w ∉ W
    · exact Or.inl ⟨h1, h2⟩
    · push Not at h2
      obtain ⟨w, hw, hwW⟩ := h2
      obtain ⟨w, rfl⟩ := hin w hwW
      exact Or.inr ⟨w, hif _ _ hw⟩
  · rintro (h1 | ⟨w, hw⟩)
    · exact h1.1
    · exact Or.inr ⟨_, hif' _ _ hw⟩
  · by_cases h2 : ∀ w, B.IsIface w (X.incl hp.clopen y) → w ∉ W
    · exact Or.inl ⟨h1, h2⟩
    · push Not at h2
      obtain ⟨w, hw, hwW⟩ := h2
      obtain ⟨w, rfl⟩ := hin w hwW
      exact Or.inr ⟨w, hif _ _ hw⟩
  · rintro (h1 | ⟨w, hw⟩)
    · exact h1.1
    · exact Or.inr ⟨_, hif' _ _ hw⟩
  · have h1 : ∀ y, tm (X.clopen hp.clopen) X (X.incl hp.clopen) y = ContinuousLinearMap.id ℝ E2 := fun y => mfderiv_opens_val (U := ⟨W, hp.clopen.2⟩) y
    rw [h1, h1]
    rfl

/-- **A part of a stable building is a stable building.** -/
theorem IsPart.isBuilding [T2Space Q] (hp : B.IsPart W l h) (hB : B.IsBuilding k δ) (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) : (B.restrict hp.clopen l h).IsBuilding k δ := by
  have ha := hp.agree
  refine ha.isBuilding hB hk hδ (disjoint_left.2 ?_) (fun y => Nat.sub_le_sub_right (hp.floor_le _ (X.incl_mem hp.clopen y)) l) (fun y hy => ?_) (fun y hy => ?_) (fun y y' hy => ?_) fun i hi => ?_
  · intro y hy ⟨p, hpn, hyp⟩
    obtain ⟨y', rfl⟩ := Sym2.mem_iff_exists.1 hyp
    rcases hB.floor_node _ _ ((ha.nodes y y').2 hpn) with h1 | h1 | h1
    · refine hB.notMem_punct ⟨(ha.nodes y y').2 hpn, h1⟩ ?_
      rcases hy with hy | hy
      · exact Or.inr hy.1
      · exact Or.inl hy.1
    · rcases hy with hy | hy
      · exact disjoint_left.1 hB.disjoint_punct (Or.inr ⟨_, h1⟩) hy.1
      · exact hy.2 _ h1 (X.incl_mem hp.clopen y')
    · rcases hy with hy | hy
      · exact hy.2 _ h1 (X.incl_mem hp.clopen y')
      · exact disjoint_left.1 hB.disjoint_punct hy.1 (Or.inr ⟨_, h1⟩)
  · exact Nat.sub_eq_zero_of_le (hp.neg _ (X.incl_mem hp.clopen y) hy.1 hy.2).le
  · exact congrArg (· - l) (hp.pos _ (X.incl_mem hp.clopen y) hy.1 hy.2)
  · exact hB.angle_empty _ _ fun h1 => hy ((ha.isIface_iff y y').1 h1)
  · have h2 := hp.le
    obtain ⟨x, hx, h3, h4⟩ := hp.nontrivial (i + l) (by omega) (by change i ≤ h - l at hi; omega)
    rw [← X.range_incl hp.clopen] at hx
    obtain ⟨y, rfl⟩ := hx
    exact ⟨y, by change B.floor _ - l = i; omega, h4⟩

end Restrict

end BuildingData

/-! ## 2. The functor -/

namespace Building

variable {k : ℕ} {δ : OrbitsStar H → ℝ}

/-- **The part `W` of a stable building.** -/
def restrict [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (α : Building H k δ) {W : Set α.dom.S} {l h : ℕ} (hp : α.data.IsPart W l h) : Building H k δ where
  dom := α.dom.clopen hp.clopen
  data := α.data.restrict hp.clopen l h
  isBuilding := hp.isBuilding α.isBuilding hk hδ

variable (H k δ) in
/-- A building with a part whose lowest floor is `l`. -/
structure Part (l : ℕ) where
  bld : Building H k δ
  W : Set bld.dom.S
  h : ℕ
  isPart : bld.data.IsPart W l h

/-- The morphisms: isomorphisms which map one part onto the other. -/
instance (l : ℕ) : CategoryTheory.Category (Part H k δ l) where
  Hom p q := {f : Iso p.bld q.bld // f.φ.φ '' p.W = q.W}
  id p := ⟨Iso.refl _, image_id _⟩
  comp {p q r} f g := ⟨f.1.trans g.1, by
    refine Eq.trans ?_ g.2
    refine Eq.trans ?_ (congrArg (g.1.φ.φ '' ·) f.2)
    rw [← image_comp]; rfl⟩
  id_comp f := Subtype.ext (Iso.ext (by ext x; rfl))
  comp_id f := Subtype.ext (Iso.ext (by ext x; rfl))
  assoc f g h := Subtype.ext (Iso.ext (by ext x; rfl))

variable [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o)

/-- The building on the part. -/
def Part.building {l : ℕ} (p : Part H k δ l) : Building H k δ := p.bld.restrict hk hδ p.isPart

/-- The inclusion. -/
def Part.incl {l : ℕ} (p : Part H k δ l) : (p.building hk hδ).dom.S → p.bld.dom.S := p.bld.dom.incl p.isPart.clopen

theorem Part.agree {l : ℕ} (p : Part H k δ l) : BuildingData.Agree (p.incl hk hδ) (p.building hk hδ).data p.bld.data l := p.isPart.agree

theorem Part.range_incl {l : ℕ} (p : Part H k δ l) : range (p.incl hk hδ) = p.W := p.bld.dom.range_incl p.isPart.clopen

theorem Part.image_eq {l : ℕ} {p q : Part H k δ l} (f : Iso p.bld q.bld) (hf : f.φ.φ '' p.W = q.W) :
    (fun y => f.φ.φ (p.incl hk hδ y)) '' univ = range (q.incl hk hδ) := by
  rw [image_univ, q.range_incl, ← hf, ← p.range_incl hk hδ, ← range_comp]; rfl

/-- **The isomorphism of the parts.** -/
def Part.map {l : ℕ} {p q : Part H k δ l} (f : p ⟶ q) : Iso (p.building hk hδ) (q.building hk hδ) :=
  isoOfAgree (p.agree hk hδ) (q.agree hk hδ) f.1 (Part.image_eq hk hδ f.1 f.2)

theorem Part.map_apply {l : ℕ} {p q : Part H k δ l} (f : p ⟶ q) (y : (p.building hk hδ).dom.S) : q.incl hk hδ ((Part.map hk hδ f).φ.φ y) = f.1.φ.φ (p.incl hk hδ y) :=
  isoOfAgree_apply _ _ _ _ y

/-- **Restriction is a functor.** -/
def restrictFunctor (l : ℕ) : CategoryTheory.Functor (Part H k δ l) (Building H k δ) where
  obj p := p.building hk hδ
  map f := Part.map hk hδ f
  map_id p := (eq_isoOfAgree (p.agree hk hδ) (p.agree hk hδ) (Iso.refl p.bld) _ (g := Iso.refl _) fun _ => rfl).symm
  map_comp {p q r} f g := by
    refine (eq_isoOfAgree (p.agree hk hδ) (r.agree hk hδ) (f.1.trans g.1) _ (g := (Part.map hk hδ f).trans (Part.map hk hδ g)) fun y => ?_).symm
    change r.incl hk hδ ((Part.map hk hδ g).φ.φ ((Part.map hk hδ f).φ.φ y)) = g.1.φ.φ (f.1.φ.φ (p.incl hk hδ y))
    rw [Part.map_apply, Part.map_apply]

end Building

/-! ## 3. The floors below and above an interface -/

namespace BuildingData

variable {X : NodedSurface} {B : BuildingData H X} {k : ℕ} {δ : OrbitsStar H → ℝ}

/-- **The floors `≤ m`.** -/
theorem IsBuilding.isPart_lower (hB : B.IsBuilding k δ) {m : ℕ} (hm : m ≤ B.top) : B.IsPart {x | B.floor x ≤ m} 0 m where
  clopen := ⟨⟨hB.floor_const {i | i ≤ m}ᶜ⟩, hB.floor_const {i | i ≤ m}⟩
  node _ _ h hx := h.2.symm.trans_le hx
  le := Nat.zero_le m
  floor_ge _ _ := Nat.zero_le _
  floor_le _ h := h
  neg z hz hn hw := by
    rcases hn with hn | ⟨w, hn⟩
    · exact hB.floor_neg z hn
    · refine absurd ?_ (hw w hn)
      have h1 := hn.2
      have h2 : B.floor z ≤ m := hz
      change B.floor w ≤ m
      omega
  pos z hz hn hw := by
    have h2 : B.floor z ≤ m := hz
    rcases hn with hn | ⟨w, hn⟩
    · have := hB.floor_pos z hn; omega
    · have h1 := hn.2
      have h3 : ¬ B.floor w ≤ m := hw w hn
      omega
  nontrivial i _ hi := by
    obtain ⟨x, hx, h⟩ := hB.nontrivial i (hi.trans hm)
    exact ⟨x, hx.trans_le hi, hx, h⟩

/-- **The floors `> m`.** -/
theorem IsBuilding.isPart_upper (hB : B.IsBuilding k δ) {m : ℕ} (hm : m < B.top) : B.IsPart {x | m < B.floor x} (m + 1) B.top where
  clopen := ⟨⟨hB.floor_const {i | m < i}ᶜ⟩, hB.floor_const {i | m < i}⟩
  node _ _ h hx := lt_of_lt_of_eq hx h.2
  le := hm
  floor_ge _ h := h
  floor_le x _ := hB.floor_le x
  neg z hz hn hw := by
    have h2 : m < B.floor z := hz
    rcases hn with hn | ⟨w, hn⟩
    · have := hB.floor_neg z hn; omega
    · have h1 := hn.2
      have h3 : ¬ m < B.floor w := hw w hn
      omega
  pos z hz hn hw := by
    have h2 : m < B.floor z := hz
    rcases hn with hn | ⟨w, hn⟩
    · exact hB.floor_pos z hn
    · refine absurd ?_ (hw w hn)
      have h1 := hn.2
      change m < B.floor w
      omega
  nontrivial i hl hi := by
    obtain ⟨x, hx, h⟩ := hB.nontrivial i hi
    exact ⟨x, by change m < B.floor x; omega, hx, h⟩

/-! ## 4. The pieces of the floors -/

variable (B) in
/-- The surface with the nodes inside the floors only; the interface pairs are left out. -/
def inner : NodedSurface where
  S := X.S
  j := X.j
  nodes := {p | ∃ x y, p = s(x, y) ∧ B.IsNode x y}
  finite_nodes := X.finite_nodes.subset (by rintro _ ⟨x, y, rfl, h⟩; exact h.1)
  not_diag := by rintro _ ⟨x, y, rfl, h⟩; exact X.not_diag _ h.1
  disjoint := by
    rintro _ ⟨x, y, rfl, h⟩ _ ⟨x', y', rfl, h'⟩
    exact X.disjoint _ h.1 _ h'.1

theorem mem_inner_nodes {x y : X.S} : s(x, y) ∈ B.inner.nodes ↔ B.IsNode x y := by
  constructor
  · rintro ⟨x', y', h, h'⟩
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h'
    · exact ⟨by rw [Sym2.eq_swap]; exact h'.1, h'.2.symm⟩
  · exact fun h => ⟨x, y, rfl, h⟩

/-- The floor is constant on the pieces. -/
theorem IsBuilding.floor_eq_of_pieceOf (hB : B.IsBuilding k δ) {x y : X.S} (h : B.inner.pieceOf x = B.inner.pieceOf y) : B.floor x = B.floor y := by
  have h1 : Continuous (Quot.lift B.floor fun _ _ h => (mem_inner_nodes.1 h).2 : B.inner.Quo → ℕ) := continuous_quot_lift _ hB.floor_const.continuous
  have h2 : (Quot.mk _ x : B.inner.Quo) ∈ connectedComponent (Quot.mk _ y : B.inner.Quo) := ConnectedComponents.coe_eq_coe'.1 h
  exact (isPreconnected_connectedComponent.image _ h1.continuousOn).subsingleton ⟨_, h2, rfl⟩ ⟨_, mem_connectedComponent, rfl⟩

/-- **A piece which does not consist of trivial cylinders is a part.** Trivial cylinders have no nodal points inside the floor, so they are pieces by themselves. -/
theorem IsBuilding.isPart_piece (hB : B.IsBuilding k δ) {x₀ : X.S} (h0 : ¬ B.IsTrivialCyl x₀) : B.IsPart {x | B.inner.pieceOf x = B.inner.pieceOf x₀} (B.floor x₀) (B.floor x₀) := by
  have hf : ∀ x, B.inner.pieceOf x = B.inner.pieceOf x₀ → B.floor x = B.floor x₀ := fun x hx => hB.floor_eq_of_pieceOf hx
  exact
    { clopen := B.inner.isClopen_piece _
      node := fun x y h hx => (B.inner.pieceOf_eq (mem_inner_nodes.2 h)).symm.trans hx
      le := le_rfl
      floor_ge := fun x hx => (hf x hx).ge
      floor_le := fun x hx => (hf x hx).le
      neg := fun x hx _ _ => hf x hx
      pos := fun x hx _ _ => hf x hx
      nontrivial := fun i h1 h2 => ⟨x₀, rfl, le_antisymm h1 h2, h0⟩ }

end BuildingData

namespace Building

variable {k : ℕ} {δ : OrbitsStar H → ℝ} [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o)

variable (H k δ) in
/-- The full subcategory of the buildings with an interface `m`, that is between the floors `m` and `m + 1`. -/
abbrev WithIface (m : ℕ) : Type 1 := CategoryTheory.ObjectProperty.FullSubcategory fun α : Building H k δ => m < α.data.top

theorem image_floor {α β : Building H k δ} (f : Iso α β) (p : ℕ → Prop) : f.φ.φ '' {x | p (α.data.floor x)} = {y | p (β.data.floor y)} := by
  ext y
  obtain ⟨x, rfl⟩ := f.φ.surjective y
  rw [f.φ.injective.mem_set_image, mem_ofPred_eq, mem_ofPred_eq, f.floor]

/-- A building with the part of the floors `≤ m`. -/
def lowerPart (m : ℕ) : CategoryTheory.Functor (WithIface H k δ m) (Part H k δ 0) where
  obj α := ⟨α.1, _, m, α.1.isBuilding.isPart_lower α.2.le⟩
  map f := ⟨f.hom, image_floor f.hom (· ≤ m)⟩

/-- A building with the part of the floors `> m`. -/
def upperPart (m : ℕ) : CategoryTheory.Functor (WithIface H k δ m) (Part H k δ (m + 1)) where
  obj α := ⟨α.1, _, α.1.data.top, α.1.isBuilding.isPart_upper α.2⟩
  map f := ⟨f.hom, image_floor f.hom (m < ·)⟩

/-- **The lower part**: the floors `≤ m`. -/
def lowerFunctor (m : ℕ) : CategoryTheory.Functor (WithIface H k δ m) (Building H k δ) := CategoryTheory.Functor.comp (lowerPart m) (restrictFunctor hk hδ 0)

/-- **The upper part**: the floors `> m`. -/
def upperFunctor (m : ℕ) : CategoryTheory.Functor (WithIface H k δ m) (Building H k δ) := CategoryTheory.Functor.comp (upperPart m) (restrictFunctor hk hδ (m + 1))

end Building

end SFT
