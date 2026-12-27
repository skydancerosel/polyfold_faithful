import SFT.Orientation.DecoSign
import SFT.Lift.OrderedDeco

/-!
# Buildings at which the sign of an ordered decoration does not matter

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Section 15.1.

Two decorations of a building with the base points `bp` differ by the orders of the punctures and by rotations of the markers by `j_x / κ_x`. If both are ordered for a total relation `r` on the orbits, only punctures over orbits which are not separated by `r` are exchanged.

* `Building.exists_rayTurn`: the rays of two decorations differ by rotations by `j_x / κ_x`;
* `Building.IsSignFree`: no free puncture lies over a bad orbit, and of two free punctures of one sign over orbits which are not separated by `r` at most one is odd; `Building.isSignFree_of_antisymm`: if `r` is antisymmetric, this means that all orbits are good and no odd
  orbit occurs twice at one sign;
* **`Building.decoSign_eq_zero`**: then the exponent of the sign for two ordered decorations is `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

namespace Weyl

variable {L : Type*} (π : L → ZMod 2) (ρ : L → ℕ)

/-- There are no inversions of odd letters, if the odd letters stand in the order of the ranks. -/
theorem invs_eq_zero_of (s : List L) (h : s.Pairwise fun x y => ρ y < ρ x → π x * π y = 0) : invs π ρ s = 0 := by
  induction s with
  | nil => rfl
  | cons x s ih =>
    have h1 := List.pairwise_cons.1 h
    rw [invs_cons, ih h1.2, add_zero, cr]
    refine List.sum_eq_zero fun z hz => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    split_ifs with h2
    exacts [h1.1 y hy h2, rfl]

/-- **The Koszul exponent of two orders of the same letters** vanishes, if only pairs are exchanged of which one letter is even. -/
theorem koszulExp_eq_zero {R : L → L → Prop} {l l' : List L} (hp : l.Perm l') (h : l.Pairwise R) (h' : l'.Pairwise R) (hR : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → R x y → R y x → π x * π y = 0) (hn : l.Nodup) : koszulExp π l l' = 0 := by
  classical
  unfold koszulExp
  refine invs_eq_zero_of π _ l ((h.and hn).imp_of_mem fun {x y} hx hy hxy hlt => ?_)
  refine hR x hx y hy hxy.2 hxy.1 ?_
  have hx' := List.idxOf_lt_length_iff.2 (hp.subset hx)
  have hy' := List.idxOf_lt_length_iff.2 (hp.subset hy)
  have h1 := List.pairwise_iff_getElem.1 h' _ _ hy' hx' (by convert hlt)
  rwa [List.getElem_idxOf, List.getElem_idxOf] at h1

end Weyl

namespace Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {k : ℕ} {δ : OrbitsStar H → ℝ} {bp : orbits H → Q} {α : Building H k δ}

/-- **The rays of two decorations** differ by rotations by `j_x / κ_x`. -/
theorem exists_rayTurn [T2Space Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi) (d d' : NumDeco bp α) : ∃ j, RayTurn α j d.ray d'.ray := by
  have h : ∀ x, ∃ j : ℕ, α.IsFree x → ∀ P, α.data.orbit x = some P → ∃ r : ℝ, 0 < r ∧ d'.ray x = r • α.dom.rot x (j / P.1.k) (d.ray x) := fun x => by
    by_cases hx : α.IsFree x
    · obtain ⟨P, hP⟩ := α.exists_orbit_of_isFree hx
      obtain ⟨j, r, hr, e⟩ := exists_rot_eq hk hδ hδ' hx hP (d.ray_ne x) (d'.ray_ne x) (d.lim x hx P hP) (d'.lim x hx P hP)
      refine ⟨j, fun _ P' hP' => ?_⟩
      obtain rfl : P = P' := Option.some.inj (hP.symm.trans hP')
      exact ⟨r, hr, e⟩
    · exact ⟨0, fun h => (hx h).elim⟩
  choose j hj using h
  exact ⟨j, fun x hx P hP => hj x hx P hP⟩

/-- **The sign of an ordered decoration does not matter**: no free puncture lies over a bad orbit, and of two different free punctures of one sign over orbits which are not separated by `r` one is even. -/
structure IsSignFree (par : orbits H → ZMod 2) (r : orbits H → orbits H → Prop) (α : Building H k δ) : Prop where
  good : ∀ x, α.IsFree x → ∀ P, α.data.orbit x = some P → ¬IsBad H P.1
  even : ∀ x y, x ≠ y → (x ∈ α.data.pos ∧ y ∈ α.data.pos ∨ x ∈ α.data.neg ∧ y ∈ α.data.neg) → ∀ P P', α.data.orbit x = some P → α.data.orbit y = some P' → r P P' → r P' P → par P * par P' = 0

variable {par : orbits H → ZMod 2} {r : orbits H → orbits H → Prop}

/-- For an antisymmetric relation: all orbits are good and no odd orbit occurs twice at one sign. -/
theorem isSignFree_of_antisymm (hr : ∀ P P', r P P' → r P' P → P = P') (h1 : ∀ x, α.IsFree x → ∀ P, α.data.orbit x = some P → ¬IsBad H P.1)
    (h2 : ∀ x y, x ≠ y → (x ∈ α.data.pos ∧ y ∈ α.data.pos ∨ x ∈ α.data.neg ∧ y ∈ α.data.neg) → ∀ P, α.data.orbit x = some P → α.data.orbit y = some P → par P = 0) : IsSignFree par r α where
  good := h1
  even x y hxy hs P P' hP hP' h3 h4 := by
    obtain rfl := hr P P' h3 h4
    rw [h2 x y hxy hs P hP hP', zero_mul]

/-- A building without free punctures. -/
theorem isSignFree_of_isEmpty (h : ∀ x, ¬α.IsFree x) : IsSignFree par r α :=
  ⟨fun x hx => (h x hx).elim, fun x _ _ hs => (hs.elim (fun h1 => h x (Or.inl h1.1)) fun h1 => h x (Or.inr h1.1)).elim⟩

/-- **The exponent of the sign for two ordered decorations** is `0`. -/
theorem decoSign_eq_zero (h : IsSignFree par r α) {d d' : NumDeco bp α} (hd : d.IsOrdered r) (hd' : d'.IsOrdered r) (j : α.dom.S → ℕ) : decoSign par α j (d.P ++ d.N) (d'.P ++ d'.N) = 0 := by
  have hP : d.P.Perm d'.P := (List.perm_ext_iff_of_nodup d.nodupP d'.nodupP).2 fun x => (d.memP x).trans (d'.memP x).symm
  have hN : d.N.Perm d'.N := (List.perm_ext_iff_of_nodup d.nodupN d'.nodupN).2 fun x => (d.memN x).trans (d'.memN x).symm
  have hdis : ∀ x, x ∈ α.data.pos → x ∈ α.data.neg → False := fun z h1 h2 => Set.disjoint_left.1 α.isBuilding.isShape.neg_pos h2 h1
  -- the relation: the order `r` at one sign, positive punctures before negative ones
  let R : α.dom.S → α.dom.S → Prop := fun x y => ((x ∈ α.data.pos ∧ y ∈ α.data.pos ∨ x ∈ α.data.neg ∧ y ∈ α.data.neg) ∧ ∀ P P', α.data.orbit x = some P → α.data.orbit y = some P' → r P P') ∨ (x ∈ α.data.pos ∧ y ∈ α.data.neg)
  have hR : ∀ e : NumDeco bp α, e.IsOrdered r → (e.P ++ e.N).Pairwise R := fun e he => List.pairwise_append.2
    ⟨he.2.imp_of_mem fun hx hy h => Or.inl ⟨Or.inl ⟨(e.memP _).1 hx, (e.memP _).1 hy⟩, h⟩, he.1.imp_of_mem fun hx hy h => Or.inl ⟨Or.inr ⟨(e.memN _).1 hx, (e.memN _).1 hy⟩, h⟩,
      fun x hx y hy => Or.inr ⟨(e.memP x).1 hx, (e.memN y).1 hy⟩⟩
  have hn : (d.P ++ d.N).Nodup := List.nodup_append.2 ⟨d.nodupP, d.nodupN, fun x hx y hy e => hdis x ((d.memP x).1 hx) ((d.memN x).1 (e ▸ hy))⟩
  have hf : ∀ (e : NumDeco bp α), ∀ x ∈ e.P ++ e.N, α.IsFree x := fun e x hx => (List.mem_append.1 hx).imp (e.memP x).1 (e.memN x).1
  rw [decoSign, List.sum_eq_zero, zero_add]
  · refine Weyl.koszulExp_eq_zero _ (hP.append hN) (hR d hd) (hR d' hd') (fun x hx y hy hxy h1 h2 => ?_) hn
    obtain ⟨P, hxP⟩ := α.exists_orbit_of_isFree (hf d x hx)
    obtain ⟨P', hyP⟩ := α.exists_orbit_of_isFree (hf d y hy)
    have e1 : ptPar par α x = par P := by rw [ptPar, hxP]; rfl
    have e2 : ptPar par α y = par P' := by rw [ptPar, hyP]; rfl
    rw [e1, e2]
    rcases h1 with ⟨s1, r1⟩ | ⟨s1, s2⟩
    · rcases h2 with ⟨-, r2⟩ | ⟨s3, s4⟩
      · exact h.even x y hxy s1 P P' hxP hyP (r1 P P' hxP hyP) (r2 P' P hyP hxP)
      · exact (s1.elim (fun h3 => hdis x h3.1 s4) fun h3 => hdis y s3 h3.2).elim
    · rcases h2 with ⟨s3, -⟩ | ⟨s3, s4⟩
      · exact (s3.elim (fun h3 => hdis y h3.1 s2) fun h3 => hdis x s1 h3.2).elim
      · exact (hdis x s1 s4).elim
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
    obtain ⟨P, hP⟩ := α.exists_orbit_of_isFree (hf d' x hx)
    rw [hP, badPar, if_neg (h.good x (hf d' x hx) P hP), mul_zero]

end Building

end SFT
