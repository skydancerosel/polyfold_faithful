import SFT.Hamiltonian.Markers
import SFT.Building.JoinClasses
import SFT.Building.FiniteClasses
import SFT.Algebra.BoundaryAlgebra

/-!
# Signed weights of the rigid curves, and the boundary identity

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14–16.

This file states which data and which properties of the perturbed solution spaces enter the Hamiltonian of a closed manifold with a stable Hamiltonian structure. It is about abstract data: a perturbation and an orientation are not mentioned.

* `Good H`: the periodic orbits which are not bad. `vars hN par`: the variables `p_γ`, `q_γ` of the good orbits: covering numbers, parities, periods.
* **`Building.RigidCount par bp`**: a rational number `σ α d` for every building `α` with a decoration `d` (the punctures in an order, a marker at each).
* `Building.faceSign`, `Building.joinWord`: the sign and the word of the free ends of a joined building.
* **`Building.BoundaryIdentity C`**: for every connected class with good free ends, the sum over the buildings with two floors, one rigid piece on each floor, is zero.
* `Building.RigidCount.finite_of_hol`: the field `finite` follows from compactness if `σ` has finite support in every class and only classes with holomorphic buildings occur.
* `Building.finite_boundary_support`: then the sum in the boundary identity has finite support.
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

/-! ## 1. The variables -/

variable (H) in
/-- The good periodic orbits. -/
abbrev Good : Type _ := {P : orbits H // ¬ IsBad H P.1}

open Classical in
/-- A good orbit as a letter; `∅` and the bad orbits are not letters. -/
def toGood : OrbitsStar H → Option (Good H)
  | none => none
  | some P => if h : IsBad H P.1 then none else some ⟨P, h⟩

theorem toGood_eq_some {o : OrbitsStar H} {g : Good H} : toGood o = some g ↔ o = some g.1 := by
  cases o with
  | none => simp [toGood]
  | some P =>
    by_cases h : IsBad H P.1
    · simp only [toGood, dif_pos h, Option.some.injEq]
      exact ⟨fun h => by simp at h, fun h1 => (g.2 (h1 ▸ h)).elim⟩
    · simp only [toGood, dif_neg h, Option.some.injEq]
      exact ⟨fun h1 => h1 ▸ rfl, fun h1 => Subtype.ext h1⟩

/-- The parity of `P ∈ P ∪ {∅}`; `0` for `∅`. -/
def opar (par : orbits H → ZMod 2) : OrbitsStar H → ZMod 2
  | none => 0
  | some P => par P

/-- **The variables of the Hamiltonian**: `p_γ`, `q_γ` for the good orbits `γ`, with the covering number `κ`, the period `T` and the parity `par γ`. For the Hamiltonian of a stable structure `par γ` is the parity of `CZ(γ) + n - 3`
(Eliashberg–Givental–Hofer, 1.7); here it is arbitrary. -/
def vars [T2Space Q] [CompactSpace Q] (hN : H.IsNondegenerate) (par : orbits H → ZMod 2) : Weyl.Vars (Good H) where
  κ P := P.1.1.k
  κ_pos P := P.1.1.one_le
  odd P := par P.1 = 1
  T P := P.1.1.T
  T_pos P := P.1.1.T_pos
  finite_le C := (finite_orbits_le (H := H) hN C).preimage Subtype.val_injective.injOn

/-- All orbits of a multiset are good. -/
def AllGood (s : Multiset (OrbitsStar H)) : Prop := ∀ o ∈ s, ∃ g : Good H, o = some g.1

namespace Building

/-! ## 2. Words and signs -/

section Words

variable {k : ℕ} {δ : OrbitsStar H → ℝ} {v u : Building H k δ}

/-- The good orbits at a list of punctures. -/
def goodWord (α : Building H k δ) (L : List α.dom.S) : List (Good H) := L.filterMap fun x => toGood (α.data.orbit x)

/-- The parity of a point of a building: the parity of the orbit. -/
def ptPar (par : orbits H → ZMod 2) (α : Building H k δ) (x : α.dom.S) : ZMod 2 := opar par (α.data.orbit x)

variable {bp : orbits H → Q} (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u)

open Classical in
/-- The positive ends of `v` which are not matched, in the order of `d`. -/
def freePos : List v.dom.S := d.P.filter fun x => ∀ z : M.dom, z.1.1 ≠ x

open Classical in
/-- The negative ends of `u` which are not matched, in the order of `d'`. -/
def freeNeg : List u.dom.S := d'.N.filter fun y => ∀ z : M.dom, (M.e z).1 ≠ y

open Classical in
/-- The matched ends: the end of `u`, then the end of `v`, pair by pair in the order of the ends of `v`. -/
def pairList : List (v.dom.S ⊕ u.dom.S) := d.P.flatMap fun x => if h : ∃ z : M.dom, z.1.1 = x then [Sum.inr (M.e h.choose).1, Sum.inl x] else []

/-- **The sign of a joined building**: the Koszul sign which brings the word of the ends `P_u N_u P_v N_v` (upper floor first) into the order (matched pairs) `P_u P_v'` `N_u' N_v`, `'` for the ends which are not matched. -/
def faceSign (par : orbits H → ZMod 2) : ℚ :=
  Weyl.koszul (Sum.elim (fun x => ptPar par v x = 1) fun y => ptPar par u y = 1) (d'.P.map Sum.inr ++ d'.N.map Sum.inr ++ d.P.map Sum.inl ++ d.N.map Sum.inl)
    (pairList M d ++ d'.P.map Sum.inr ++ (freePos M d).map Sum.inl ++ (freeNeg M d').map Sum.inr ++ d.N.map Sum.inl)

/-- **The word of the free ends of a joined building**: `q^{N_u' N_v} p^{P_u P_v'}`. -/
def joinWord (V : Weyl.Vars (Good H)) : Weyl.W V :=
  Weyl.word V (goodWord u (freeNeg M d') ++ goodWord v d.N) (goodWord u d'.P ++ goodWord v (freePos M d))

/-- The decorations fit to a matching: at every matched pair the two markers form the matching angle. -/
def Fits : Prop := ∀ z : M.dom, (d.ray z.1.1, d'.ray (M.e z).1) ∈ M.angle z

end Words

variable [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 3. The signed weights -/

/-- **The signed weights of the rigid curves.** `σ α d` is the sum over the branches of the perturbation through `α` of their weights, with the sign of the orientation of the solution space at `α` which belongs to the decoration `d` (`0` if `α` is not a
solution of index one). The number of the automorphisms is not included.

*From the perturbation* (Fish–Hofer, Lecture 16: transversality and compactness of the solution spaces of a perturbation which is compatible with the gluings):
* `rigid`: a solution of index one has one floor, no marked points, is connected and not a trivial cylinder;
* `finite`: there are finitely many isomorphism classes with a bound for period, genus and area (see `RigidCount.finite_of_hol`).

*From the coherent orientations* (Fish–Hofer, Lectures 14, 15; Eliashberg–Givental–Hofer, 1.8):
* `odd`: the parity of the index is the sum of the parities of the ends;
* `iso`: isomorphisms with the same order of the ends and the same markers up to positive factors preserve the weights and the orientation;
* `renumber`: another order of the ends changes the orientation by the Koszul sign;
* `rotate`: the rotation of one marker by `1/κ` preserves the orientation at a good orbit, and reverses it at a bad orbit. -/
structure RigidCount (δ : WeightSequence J) (par : orbits H → ZMod 2) (bp : orbits H → Q) where
  σ : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α → ℚ
  rigid : ∀ α d, σ α d ≠ 0 → α.data.top = 0 ∧ α.data.mark = ∅ ∧ α.cls.IsConn ∧ ∀ x, ¬ α.data.IsTrivialCyl x
  finite : ∀ C : ℝ, {z : Cl H 3 (δ.δ 0).δ | (∃ d, σ z.out d ≠ 0) ∧ totalPeriod z.out.cls.1.2.2.2 + (z.out.cls.1.1.sum : ℝ) + z.out.cls.2 ≤ C}.Finite
  odd : ∀ α d, σ α d ≠ 0 → Weyl.wpar (ptPar par α) (d.P ++ d.N) = 1
  iso : ∀ {α β : Building H 3 (δ.δ 0).δ} (f : Iso α β) (d : Deco bp α) (d' : Deco bp β), d'.N = d.N.map f.φ.φ → d'.P = d.P.map f.φ.φ →
    (∀ x, x ∈ α.data.pos ∨ x ∈ α.data.neg → ∃ r : ℝ, 0 < r ∧ d'.ray (f.φ.φ x) = r • f.φ.D x (d.ray x)) → σ β d' = σ α d
  renumber : ∀ α (d d' : Deco bp α), d.ray = d'.ray → σ α d' = Weyl.koszul (fun x => ptPar par α x = 1) (d.P ++ d.N) (d'.P ++ d'.N) * σ α d
  rotate : ∀ α (d d' : Deco bp α) (x : α.dom.S) (o : orbits H), d.N = d'.N → d.P = d'.P → x ∈ α.data.pos ∨ x ∈ α.data.neg → α.data.orbit x = some o → (∀ y, y ≠ x → d'.ray y = d.ray y) →
    d'.ray x = α.dom.rot x (1 / o.1.k) (d.ray x) → open Classical in σ α d' = (if IsBad H o.1 then -1 else 1) * σ α d

/-- The isomorphism classes of the buildings of height one. -/
abbrev ClOne (δ : WeightSequence J) : Type _ := {z : Cl H 3 (δ.δ 0).δ // z.out.data.top = 0}

/-- The joined building of two representatives, `x.1` below and `x.2` above. -/
abbrev joinOut (x : ClOne δ × ClOne δ) (M : PMatching x.1.1.out x.2.1.out) : Building H 3 (δ.δ 0).δ := join le_rfl (δ.δ 0).pos (δ.δ 0).lt x.1.2 x.2.2 M

variable {par : orbits H → ZMod 2} {bp : orbits H → Q}

/-- **The boundary identity.** Let `a` be a connected class with good orbits at the free ends. The boundary points of the one-dimensional solution space of the class `a` are the buildings with two floors, one rigid curve `v` on the lower floor, one rigid curve
`u` on the upper floor, and trivial cylinders; these are the joined buildings of `v` and `u` along the partial matchings `M ≠ ∅`, and each class occurs with the weight `1/#Aut` if one takes all `M` with the factor `1/(#Aut v #Aut u)` (`Building.sum_isJoin`).
The identity says that the sum of the signed weights of these points, with the word of the free ends, is zero; the markers at the matched ends are chosen such that they fit.

*From the perturbation*: the solution spaces of index two are compact, one-dimensional after division by the translations, their boundary points are the buildings above, and the weight of a joined building is the product of the weights of the two curves; hence the sum of
the boundary with orientations is zero by Stokes' theorem.
*From the coherent orientations*: the boundary orientation at the joined building is `(-1)` times the orientation glued from the orientation of `u` and the orientation of `v`, in this order (upper floor first, as in `stackGlueOr`); the comparison with the order of the
free ends is `faceSign`.

The sum has finite support under the hypotheses of `finite_boundary_support`; for the decorations `RigidCount.fitTo` it has finite support without further hypotheses, by `RigidCount.sum_pair` and `Weyl.Pieces.bdSum_support`. -/
def BoundaryIdentity (hN : H.IsNondegenerate) (C : RigidCount δ par bp) : Prop :=
  ∀ a : BClass H, a.IsConn → AllGood a.1.2.2.1 → AllGood a.1.2.2.2 →
    ∀ (d : ∀ (x : ClOne δ × ClOne δ) (_ : PMatching x.1.1.out x.2.1.out), Deco bp x.1.1.out) (d' : ∀ (x : ClOne δ × ClOne δ) (_ : PMatching x.1.1.out x.2.1.out), Deco bp x.2.1.out), (∀ x M, Fits M (d x M) (d' x M)) →
      ∑ᶠ x : ClOne δ × ClOne δ, ∑ᶠ M ∈ {M : PMatching x.1.1.out x.2.1.out | M.dom.Nonempty ∧ (joinOut x M).cls = a},
        (wt x.1.1.out * wt x.2.1.out * (-1) * faceSign M (d x M) (d' x M) par * C.σ _ (d' x M) * C.σ _ (d x M)) • joinWord M (d x M) (d' x M) (vars hN par) = 0

/-! ## 4. Finiteness from compactness -/

/-- **The field `finite` from compactness**: if only curves without marked points in classes with holomorphic buildings occur, and finitely many in each class, there are finitely many with a bound for period, genus and area. -/
theorem RigidCount.finite_of_hol (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (σ : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α → ℚ) (h0 : ∀ α d, σ α d ≠ 0 → α.data.mark = ∅) (h1 : ∀ α d, σ α d ≠ 0 → SFT.maxHeight δ α.inv ≠ 0)
    (h2 : ∀ a : BClass H, {z : Cl H 3 (δ.δ 0).δ | (∃ d, σ z.out d ≠ 0) ∧ z.out.cls = a}.Finite) (C : ℝ) :
    {z : Cl H 3 (δ.δ 0).δ | (∃ d, σ z.out d ≠ 0) ∧ totalPeriod z.out.cls.1.2.2.2 + (z.out.cls.1.1.sum : ℝ) + z.out.cls.2 ≤ C}.Finite :=
  hc.finite_isoClasses_le hN 0 {z | ∃ d, σ z.out d ≠ 0} (fun z ⟨d, hd⟩ => ⟨by change z.out.data.mark.ncard ≤ 0; rw [h0 _ d hd, ncard_empty], h1 _ d hd⟩) h2 C

/-- **The sum in the boundary identity is finite** if only classes with holomorphic buildings occur, and finitely many curves in each class. -/
theorem finite_boundary_support (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (C : RigidCount δ par bp) (h1 : ∀ α d, C.σ α d ≠ 0 → SFT.maxHeight δ α.inv ≠ 0) (h2 : ∀ a : BClass H, {z : Cl H 3 (δ.δ 0).δ | (∃ d, C.σ z.out d ≠ 0) ∧ z.out.cls = a}.Finite)
    (a : BClass H) (ha : a.IsConn) : {x : ClOne δ × ClOne δ | (∃ d, C.σ x.1.1.out d ≠ 0) ∧ (∃ d, C.σ x.2.1.out d ≠ 0) ∧ ∃ M, (joinOut x M).cls = a}.Finite := by
  have h := hc.finite_join_support hN {z | ∃ d, C.σ z.out d ≠ 0} (fun z ⟨d, hd⟩ => (C.rigid _ d hd).1) (fun z ⟨d, hd⟩ => ⟨(C.rigid _ d hd).2.2.1, h1 _ d hd⟩) h2 a ha
  refine Finite.of_finite_image (f := fun x : ClOne δ × ClOne δ => (x.1.1, x.2.1)) (h.subset ?_) fun x _ y _ hxy => Prod.ext (Subtype.ext (congrArg Prod.fst hxy)) (Subtype.ext (congrArg Prod.snd hxy))
  rintro _ ⟨x, ⟨hx, hx', M, hM⟩, rfl⟩
  exact ⟨hx, hx', M, hM⟩

end Building

end SFT
