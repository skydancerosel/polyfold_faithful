import SFT.Building.RestrictMaps
import SFT.Building.Stack
import SFT.Perturbation.MarkedFamily

/-!
# Pieces joined at their free punctures

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.C3.

Let `B_b` be finitely many buildings of height one, and let some of their free punctures be paired, a positive one with a negative one. The disjoint union of the domains, with these pairs as additional nodal pairs, is a noded surface `W`. It is
used for the pieces of a building `p`, with the pairs which are joined in `p` by an interface or by a chain of trivial cylinders: then `W` is the domain of `p` without the trivial cylinders. In general it is not the domain of a building, since the
heights of the pieces need not be consistent.

* `IsEndPairing`: a pairing of the free punctures; `isEndPairing_empty`.
* `JoinedDomain`: the surface `W = ⨆ W_i`, the embeddings `e_b`, and data of punctures, marked points, orbits and maps on `W`, whose interface pairs are the pairs of the pairing. So every `B_b` lies in these data (`BuildingData.IsRestr`).
* **`exists_joinedDomain`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General

noncomputable section

namespace SFT

open NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {K : Type} [Finite K] {I : K → Type} [∀ b, Finite (I b)] {Y : ∀ b, I b → NodalSurface 0} (B : ∀ b, BuildingData H (NodedSurface.sigma (Y b)))

/-- **A pairing of free punctures**: a partial matching, which pairs positive with negative punctures. -/
structure IsEndPairing (J : (Σ b, (NodedSurface.sigma (Y b)).S) → (Σ b, (NodedSurface.sigma (Y b)).S) → Prop) : Prop where
  symm : ∀ e e', J e e' → J e' e
  unique : ∀ e e' e'', J e e' → J e e'' → e' = e''
  sign : ∀ e e', J e e' → (e.2 ∈ (B e.1).neg ∧ e'.2 ∈ (B e'.1).pos) ∨ (e.2 ∈ (B e.1).pos ∧ e'.2 ∈ (B e'.1).neg)

/-- No punctures are paired. -/
theorem isEndPairing_empty : IsEndPairing B fun _ _ => False := ⟨fun _ _ h => h, fun _ _ _ h => h.elim, fun _ _ h => h.elim⟩

/-- **The surface which is obtained from the domains of the `B_b`** when the pairs of `J` are added to the nodal pairs, and data on it. -/
structure JoinedDomain (J : (Σ b, (NodedSurface.sigma (Y b)).S) → (Σ b, (NodedSurface.sigma (Y b)).S) → Prop) where
  I₀ : Type
  [fintypeI : Fintype I₀]
  W : I₀ → NodalSurface 0
  e : ∀ b, (NodedSurface.sigma (Y b)).S → (NodedSurface.sigma W).S
  inj : ∀ {b b' y y'}, e b y = e b' y' → (⟨b, y⟩ : Σ b, (NodedSurface.sigma (Y b)).S) = ⟨b', y'⟩
  surj : ∀ w, ∃ b y, e b y = w
  nodes : ∀ b y b' y', s(e b y, e b' y') ∈ (NodedSurface.sigma W).nodes ↔ (∃ h : b = b', s(y, h ▸ y') ∈ (NodedSurface.sigma (Y b)).nodes) ∨ J ⟨b, y⟩ ⟨b', y'⟩
  /-- the punctures, marked points, orbits and maps; the floors serve only to tell the interface pairs from the other nodal pairs -/
  data : BuildingData H (NodedSurface.sigma W)
  marked : IsMarkedData data
  restr : ∀ b, (B b).IsRestr data (e b)
  neg : ∀ b y, e b y ∈ data.neg ↔ y ∈ (B b).neg ∧ ∀ x, ¬ J ⟨b, y⟩ x
  pos : ∀ b y, e b y ∈ data.pos ↔ y ∈ (B b).pos ∧ ∀ x, ¬ J ⟨b, y⟩ x

attribute [instance] JoinedDomain.fintypeI

variable {B}

/-- **The joined surface exists.** -/
theorem exists_joinedDomain {J : (Σ b, (NodedSurface.sigma (Y b)).S) → (Σ b, (NodedSurface.sigma (Y b)).S) → Prop} (hJ : IsEndPairing B J) {k : ℕ} {δ : K → OrbitsStar H → ℝ} (hB : ∀ b, (B b).IsBuilding k (δ b)) (ht : ∀ b, (B b).top = 0) :
    Nonempty (JoinedDomain B J) := by
  classical
  -- the ends
  have hE : ∀ {e e'}, J e e' → e.2 ∈ (B e.1).neg ∪ (B e.1).pos := fun h => (hJ.sign _ _ h).elim (fun h => Or.inl h.1) fun h => Or.inr h.1
  have hEn : ∀ {b y}, y ∈ (B b).neg ∪ (B b).pos → y ∉ (NodedSurface.sigma (Y b)).nodalPts := fun {b y} h h' => disjoint_left.1 (hB b).free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) h'
  have hnp : ∀ {b y}, y ∈ (B b).neg → y ∉ (B b).pos := fun {b y} h h' => disjoint_left.1 (hB b).neg_pos h h'
  let N : Set (Sym2 (Σ b, (NodedSurface.sigma (Y b)).S)) := {q | ∃ e e', J e e' ∧ q = s(e, e')}
  have hNm : ∀ {a a'}, s(a, a') ∈ N ↔ J a a' := fun {a a'} => by
    constructor
    · rintro ⟨e, e', h, h'⟩
      rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h, hJ.symm _ _ h]
    · exact fun h => ⟨a, a', h, rfl⟩
  have hNx : ∀ q ∈ N, ∀ x ∈ q, ∃ x', q = s(x, x') ∧ J x x' := by
    rintro q hq x hx
    obtain ⟨x', rfl⟩ := Sym2.mem_iff_exists.1 hx
    exact ⟨x', rfl, hNm.1 hq⟩
  have hfE : {e : Σ b, (NodedSurface.sigma (Y b)).S | e.2 ∈ (B e.1).neg ∪ (B e.1).pos}.Finite := by
    refine (finite_iUnion fun b => ((hB b).finite_neg.union (hB b).finite_pos).image (Sigma.mk (β := fun b => (NodedSurface.sigma (Y b)).S) b)).subset ?_
    rintro ⟨b, y⟩ h; exact mem_iUnion.2 ⟨b, y, h, rfl⟩
  have hN : N.Finite := by
    refine ((hfE.prod hfE).image fun q : (Σ b, (NodedSurface.sigma (Y b)).S) × (Σ b, (NodedSurface.sigma (Y b)).S) => s(q.1, q.2)).subset ?_
    rintro _ ⟨e, e', h, rfl⟩; exact ⟨(e, e'), ⟨hE h, hE (hJ.symm _ _ h)⟩, rfl⟩
  have hd : ∀ q ∈ N, ¬ q.IsDiag := by
    rintro _ ⟨e, e', h, rfl⟩ hdiag
    obtain rfl : e = e' := Sym2.mk_isDiag_iff.1 hdiag
    rcases hJ.sign _ _ h with h | h
    exacts [hnp h.1 h.2, hnp h.2 h.1]
  have h1 : ∀ q ∈ N, ∀ q' ∈ N, ∀ x, x ∈ q → x ∈ q' → q = q' := fun q hq q' hq' x hx hx' => by
    obtain ⟨a, rfl, ha⟩ := hNx q hq x hx
    obtain ⟨a', rfl, ha'⟩ := hNx q' hq' x hx'
    rw [hJ.unique _ _ _ ha ha']
  have h2 : ∀ q ∈ N, ∀ b, ∀ y ∈ (NodedSurface.sigma (Y b)).nodalPts, (⟨b, y⟩ : Σ b, (NodedSurface.sigma (Y b)).S) ∉ q := fun q hq b y hy hx => by
    obtain ⟨a, -, ha⟩ := hNx q hq _ hx
    exact hEn (hE ha) hy
  let D : NodedSurface := disj (fun b => NodedSurface.sigma (Y b)) N hN hd h1 h2
  have hDn : ∀ b y b' y', s((⟨b, y⟩ : Σ b, (NodedSurface.sigma (Y b)).S), (⟨b', y'⟩ : Σ b, (NodedSurface.sigma (Y b)).S)) ∈ D.nodes ↔ (∃ h : b = b', s(y, h ▸ y') ∈ (NodedSurface.sigma (Y b)).nodes) ∨ J ⟨b, y⟩ ⟨b', y'⟩ := fun b y b' y' => by
    refine or_congr ⟨?_, ?_⟩ hNm
    · rintro ⟨i, q, hq, h⟩
      induction q using Sym2.inductionOn with
      | _ x x' =>
        rcases Sym2.eq_iff.1 h with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · obtain rfl : b = i := congrArg Sigma.fst h3
          obtain rfl : b' = b := congrArg Sigma.fst h4
          exact ⟨rfl, by rw [sigma_mk_injective h3, sigma_mk_injective h4]; exact hq⟩
        · obtain rfl : b = i := congrArg Sigma.fst h3
          obtain rfl : b' = b := congrArg Sigma.fst h4
          exact ⟨rfl, by rw [sigma_mk_injective h3, sigma_mk_injective h4, Sym2.eq_swap]; exact hq⟩
    · rintro ⟨rfl, h⟩; exact ⟨b, _, h, rfl⟩
  obtain ⟨I₀, hI₀, W, ⟨ψ⟩⟩ := D.exists_iso_sigma
  let _ : Fintype I₀ := Fintype.ofFinite I₀
  let t : (NodedSurface.sigma W).S → Σ b, (NodedSurface.sigma (Y b)).S := ψ.φ
  let g : (Σ b, (NodedSurface.sigma (Y b)).S) → (NodedSurface.sigma W).S := ψ.symm.φ
  have htg : ∀ x, t (g x) = x := fun x => ψ.φ_symm_apply x
  have hgt : ∀ w, g (t w) = w := fun w => ψ.symm_φ_apply w
  let e : ∀ b, (NodedSurface.sigma (Y b)).S → (NodedSurface.sigma W).S := fun b y => g ⟨b, y⟩
  have hte : ∀ b y, t (e b y) = ⟨b, y⟩ := fun b y => htg _
  have hWn : ∀ w w', s(w, w') ∈ (NodedSurface.sigma W).nodes ↔ s(t w, t w') ∈ D.nodes := fun w w' => (ψ.mem_nodes_iff w w').symm
  have hen : ∀ b y b' y', s(e b y, e b' y') ∈ (NodedSurface.sigma W).nodes ↔ (∃ h : b = b', s(y, h ▸ y') ∈ (NodedSurface.sigma (Y b)).nodes) ∨ J ⟨b, y⟩ ⟨b', y'⟩ := fun b y b' y' => by
    rw [hWn, hte, hte]; exact hDn b y b' y'
  have hem : ∀ b, NodedSurface.IsEmb (X := NodedSurface.sigma W) (Y := NodedSurface.sigma (Y b)) (e b) := fun b => (NodedSurface.isEmb_iso ψ.symm).comp (NodedSurface.isEmb_inj (𝒴 := fun b => NodedSurface.sigma (Y b)) b)
  -- the data
  let A : BuildingData H (NodedSurface.sigma W) :=
    { neg := {w | (t w).2 ∈ (B (t w).1).neg ∧ ∀ x, ¬ J (t w) x}
      mark := {w | (t w).2 ∈ (B (t w).1).mark}
      pos := {w | (t w).2 ∈ (B (t w).1).pos ∧ ∀ x, ¬ J (t w) x}
      top := 1
      floor := fun w => if (t w).2 ∈ (B (t w).1).neg ∧ ∃ x, J (t w) x then 1 else 0
      orbit := fun w => (B (t w).1).orbit (t w).2
      a := fun w => (B (t w).1).a (t w).2
      u := fun w => (B (t w).1).u (t w).2
      angle := fun _ _ => ∅ }
  have ga : ∀ b y, e b y ∈ A.neg ↔ y ∈ (B b).neg ∧ ∀ x, ¬ J ⟨b, y⟩ x := fun b y => by
    change (t (e b y)).2 ∈ (B (t (e b y)).1).neg ∧ (∀ x, ¬ J (t (e b y)) x) ↔ _; rw [hte]
  have gp : ∀ b y, e b y ∈ A.pos ↔ y ∈ (B b).pos ∧ ∀ x, ¬ J ⟨b, y⟩ x := fun b y => by
    change (t (e b y)).2 ∈ (B (t (e b y)).1).pos ∧ (∀ x, ¬ J (t (e b y)) x) ↔ _; rw [hte]
  have gm : ∀ b y, e b y ∈ A.mark ↔ y ∈ (B b).mark := fun b y => by
    change (t (e b y)).2 ∈ (B (t (e b y)).1).mark ↔ _; rw [hte]
  have gf : ∀ b y, A.floor (e b y) = if y ∈ (B b).neg ∧ ∃ x, J ⟨b, y⟩ x then 1 else 0 := fun b y => by
    change (if (t (e b y)).2 ∈ (B (t (e b y)).1).neg ∧ ∃ x, J (t (e b y)) x then 1 else 0) = _; rw [hte]
  have hs : ∀ w, ∃ b y, e b y = w := fun w => ⟨(t w).1, (t w).2, hgt w⟩
  -- the interface pairs
  have hif : ∀ b y b' y', A.IsIface (e b y) (e b' y') ↔ J ⟨b, y⟩ ⟨b', y'⟩ ∧ y ∈ (B b).pos := fun b y b' y' => by
    constructor
    · rintro ⟨h3, h4⟩
      rw [gf, gf] at h4
      have h5 : y' ∈ (B b').neg ∧ ∃ x, J ⟨b', y'⟩ x := by
        by_contra h5; rw [if_neg h5] at h4; omega
      rcases (hen _ _ _ _).1 h3 with ⟨rfl, h6⟩ | h6
      · exact absurd (⟨_, h6, Sym2.mem_mk_right _ _⟩ : y' ∈ (NodedSurface.sigma (Y b)).nodalPts) (hEn (Or.inl h5.1))
      · refine ⟨h6, (hJ.sign _ _ h6).elim (fun h => absurd h.2 (hnp h5.1)) fun h => h.1⟩
    · rintro ⟨h3, h4⟩
      have h5 : y' ∈ (B b').neg := (hJ.sign _ _ h3).elim (fun h => absurd h4 (hnp h.1)) fun h => h.2
      refine ⟨(hen _ _ _ _).2 (Or.inr h3), ?_⟩
      rw [gf, gf, if_pos ⟨h5, _, hJ.symm _ _ h3⟩, if_neg fun h => hnp h.1 h4]
  have hCi : ∀ b y y', ¬ (B b).IsIface y y' := fun b y y' h => by
    have h3 := (hB b).floor_le y'
    have := h.2; rw [ht b] at h3; omega
  have hCp : ∀ b, (B b).posAll = (B b).pos := fun b => union_eq_left.2 fun y ⟨y', h⟩ => absurd h (hCi b _ _)
  have hCn : ∀ b, (B b).negAll = (B b).neg := fun b => union_eq_left.2 fun y ⟨y', h⟩ => absurd h (hCi b _ _)
  have hnod : ∀ b y, e b y ∈ (NodedSurface.sigma W).nodalPts ↔ y ∈ (NodedSurface.sigma (Y b)).nodalPts ∨ ∃ x, J ⟨b, y⟩ x := fun b y => by
    constructor
    · rintro ⟨q, hq, h3⟩
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 h3
      obtain ⟨b', y', rfl⟩ := hs w
      rcases (hen _ _ _ _).1 hq with ⟨rfl, h6⟩ | h6
      · exact Or.inl ⟨_, h6, Sym2.mem_mk_left _ _⟩
      · exact Or.inr ⟨_, h6⟩
    · rintro (⟨q, hq, h3⟩ | ⟨⟨b', y'⟩, h3⟩)
      · obtain ⟨y', rfl⟩ := Sym2.mem_iff_exists.1 h3
        exact ⟨_, (hen b y b y').2 (Or.inl ⟨rfl, hq⟩), Sym2.mem_mk_left _ _⟩
      · exact ⟨_, (hen _ _ _ _).2 (Or.inr h3), Sym2.mem_mk_left _ _⟩
  have hfin : ∀ S : ∀ b, Set (NodedSurface.sigma (Y b)).S, (∀ b, (S b).Finite) → {w : (NodedSurface.sigma W).S | (t w).2 ∈ S (t w).1}.Finite := fun S hS => by
    refine (finite_iUnion fun b => (hS b).image (e b)).subset fun w hw => mem_iUnion.2 ⟨(t w).1, (t w).2, hw, hgt w⟩
  refine ⟨⟨I₀, W, e, fun {b b' y y'} h => ?_, hs, hen, A, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun b => ⟨hem b, fun y => ?_, fun y => ?_, gm b, fun y => ?_, fun y y' h => ?_, fun y => ?_, fun y => ?_, fun y => ?_, fun y y' h => absurd h (hCi b _ _)⟩, ga, gp⟩⟩
  · rw [← hte b y, h, hte]
  · exact (hfin (fun b => (B b).neg) fun b => (hB b).finite_neg).subset fun w h => h.1
  · exact hfin (fun b => (B b).mark) fun b => (hB b).finite_mark
  · exact (hfin (fun b => (B b).pos) fun b => (hB b).finite_pos).subset fun w h => h.1
  · exact disjoint_left.2 fun w h h' => disjoint_left.1 (hB _).neg_mark h.1 h'
  · exact disjoint_left.2 fun w h h' => disjoint_left.1 (hB _).neg_pos h.1 h'.1
  · exact disjoint_left.2 fun w h h' => disjoint_left.1 (hB _).mark_pos h h'.1
  · refine disjoint_left.2 fun w h h' => ?_
    obtain ⟨b, y, rfl⟩ := hs w
    rcases (hnod b y).1 h' with h3 | ⟨x, h3⟩
    · refine disjoint_left.1 (hB b).free_nodal ?_ h3
      rcases h with (h | h) | h
      exacts [Or.inl (Or.inl ((ga _ _).1 h).1), Or.inl (Or.inr ((gm _ _).1 h)), Or.inr ((gp _ _).1 h).1]
    · rcases h with (h | h) | h
      · exact ((ga _ _).1 h).2 _ h3
      · have h4 := (gm _ _).1 h
        exact (hE h3).elim (fun h5 => disjoint_left.1 (hB b).neg_mark h5 h4) fun h5 => disjoint_left.1 (hB b).mark_pos h4 h5
      · exact ((gp _ _).1 h).2 _ h3
  · rw [hCp]
    constructor
    · rintro (h | ⟨w, h⟩)
      · exact ((gp _ _).1 h).1
      · obtain ⟨b', y', rfl⟩ := hs w
        exact ((hif _ _ _ _).1 h).2
    · intro h
      by_cases h3 : ∃ x, J ⟨b, y⟩ x
      · obtain ⟨⟨b', y'⟩, h3⟩ := h3
        exact Or.inr ⟨e b' y', (hif _ _ _ _).2 ⟨h3, h⟩⟩
      · exact Or.inl ((gp _ _).2 ⟨h, not_exists.1 h3⟩)
  · rw [hCn]
    constructor
    · rintro (h | ⟨w, h⟩)
      · exact ((ga _ _).1 h).1
      · obtain ⟨b', y', rfl⟩ := hs w
        have h3 := (hif _ _ _ _).1 h
        exact (hJ.sign _ _ h3.1).elim (fun h => absurd h3.2 (hnp h.1)) fun h => h.2
    · intro h
      by_cases h3 : ∃ x, J ⟨b, y⟩ x
      · obtain ⟨⟨b', y'⟩, h3⟩ := h3
        exact Or.inr ⟨e b' y', (hif _ _ _ _).2 ⟨hJ.symm _ _ h3, (hJ.sign _ _ h3).elim (fun h => h.2) fun h4 => absurd h4.1 (hnp h)⟩⟩
      · exact Or.inl ((ga _ _).2 ⟨h, not_exists.1 h3⟩)
  · constructor
    · rintro (((h | h) | h) | h)
      · exact Or.inl (Or.inl (Or.inl ((ga _ _).1 h).1))
      · exact Or.inl (Or.inl (Or.inr ((gm _ _).1 h)))
      · exact Or.inl (Or.inr ((gp _ _).1 h).1)
      · rcases (hnod _ _).1 h with h | ⟨x, h⟩
        · exact Or.inr h
        · exact (hE h).elim (fun h => Or.inl (Or.inl (Or.inl h))) fun h => Or.inl (Or.inr h)
    · intro h
      by_cases h3 : ∃ x, J ⟨b, y⟩ x
      · exact Or.inr ((hnod _ _).2 (Or.inr h3))
      · rcases h with ((h | h) | h) | h
        · exact Or.inl (Or.inl (Or.inl ((ga _ _).2 ⟨h, not_exists.1 h3⟩)))
        · exact Or.inl (Or.inl (Or.inr ((gm _ _).2 h)))
        · exact Or.inl (Or.inr ((gp _ _).2 ⟨h, not_exists.1 h3⟩))
        · exact Or.inr ((hnod _ _).2 (Or.inl h))
  · have h3 : ∀ y ∈ (NodedSurface.sigma (Y b)).nodalPts, A.floor (e b y) = 0 := fun y hy => by
      rw [gf, if_neg fun h => hEn (Or.inl h.1) hy]
    exact ⟨(hen _ _ _ _).2 (Or.inl ⟨rfl, h.1⟩), (h3 y ⟨_, h.1, Sym2.mem_mk_left _ _⟩).trans (h3 y' ⟨_, h.1, Sym2.mem_mk_right _ _⟩).symm⟩
  · change _ = (B (t (e b y)).1).orbit (t (e b y)).2; rw [hte]
  · change _ = (B (t (e b y)).1).a (t (e b y)).2; rw [hte]
  · change _ = (B (t (e b y)).1).u (t (e b y)).2; rw [hte]

end SFT
