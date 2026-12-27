import SFT.Building.JoinCount
import SFT.Building.FiniteClasses

/-!
# The class of a joined building, and finitely many pairs with a given class

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.6 and §2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 3.4.

Let `v` and `u` be buildings with one floor and `M` a matching of a part of the positive ends of `v` with a part of the negative ends of `u`.

* `PMatching.orbits`, `lowOrbits`, `uppOrbits`: the periodic orbits at the matched pairs, at the free negative ends of `u` and at the free positive ends of `v`; `PMatching.labels_pos`, `PMatching.labels_neg`.
* `Building.inv_plus`: the invariant of `v` with additional trivial cylinders.
* **`Building.inv_join`**: the invariant of `join M`: areas, Euler characteristics and numbers of marked points are added, the negative ends are those of `v` and the free ones of `u`, the positive ends are those of `u` and the free ones of `v`.
* **`Building.genus_join`**: `g = g_v + g_u + #M - 1` for connected `v`, `u` and `join M`.
* **`ModuliCompact.finite_join_support`**: for a set `S` of isomorphism classes of connected buildings with one floor, each with the invariant of a holomorphic building, and with finitely many elements in each class of `BClass H`, only finitely
  many pairs `(v, u)` of elements of `S` have a matching `M` for which `join M` is connected and has a given class `a`. So the sums over such pairs are finite.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {k : ℕ} {δ : OrbitsStar H → ℝ}

open CylEnd NodedSurface

/-! ## 1. Labels of families -/

theorem labels_univ_comp {S S' L : Type*} {g : S → S'} (hg : Injective g) (f : S' → L) : labels (univ : Set S) (fun s => f (g s)) = labels (range g) f := by
  rw [← image_univ]
  exact (labels_image hg.injOn fun _ _ => rfl).symm

namespace Building

variable {v u : Building H k δ}

namespace PMatching

variable (M : PMatching v u)

/-- The periodic orbits at the matched pairs. -/
def orbits : Multiset (OrbitsStar H) := labels (univ : Set M.dom) fun z => v.data.orbit z.1.1

/-- The periodic orbits at the negative ends of `u` which are not matched. -/
def lowOrbits : Multiset (OrbitsStar H) := labels (univ : Set M.LowS) fun s => u.data.orbit s.1.1

/-- The periodic orbits at the positive ends of `v` which are not matched. -/
def uppOrbits : Multiset (OrbitsStar H) := labels (univ : Set M.UppS) fun s => v.data.orbit s.1.1

theorem labels_pos : v.inv.2.2 = M.orbits + M.uppOrbits := by
  have h1 : M.orbits = labels (range fun z : M.dom => z.1.1) v.data.orbit := labels_univ_comp (g := fun z : M.dom => z.1.1) (fun z z' h => Subtype.ext (Subtype.ext h)) _
  have h2 : M.uppOrbits = labels (range fun z : M.UppS => z.1.1) v.data.orbit := labels_univ_comp (g := fun z : M.UppS => z.1.1) (fun z z' h => Subtype.ext (Subtype.ext h)) _
  have hf := v.isBuilding.finite_pos
  rw [h1, h2, ← labels_union (hf.subset (by rintro _ ⟨z, rfl⟩; exact z.1.2)) (hf.subset (by rintro _ ⟨z, rfl⟩; exact z.1.2))]
  · refine congrArg (fun A => labels A v.data.orbit) (Set.ext fun x => ⟨fun hx => ?_, ?_⟩)
    · by_cases h : (⟨x, hx⟩ : v.data.pos) ∈ M.dom
      · exact Or.inl ⟨⟨_, h⟩, rfl⟩
      · exact Or.inr ⟨⟨_, h⟩, rfl⟩
    · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩) <;> exact z.1.2
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨s, h⟩
    exact s.2 ((Subtype.ext h : s.1 = z.1) ▸ z.2)

theorem labels_neg : u.inv.2.1 = M.orbits + M.lowOrbits := by
  have h0 : M.orbits = labels (univ : Set M.dom) fun z => u.data.orbit (M.e z).1 := congrArg (labels univ) (funext fun z => M.orbit z)
  have h1 : M.orbits = labels (range fun z : M.dom => (M.e z).1) u.data.orbit := h0.trans (labels_univ_comp (g := fun z : M.dom => (M.e z).1) (fun z z' h => M.e.injective (Subtype.ext h)) _)
  have h2 : M.lowOrbits = labels (range fun z : M.LowS => z.1.1) u.data.orbit := labels_univ_comp (g := fun z : M.LowS => z.1.1) (fun z z' h => Subtype.ext (Subtype.ext h)) _
  have hf := u.isBuilding.finite_neg
  rw [h1, h2, ← labels_union (hf.subset (by rintro _ ⟨z, rfl⟩; exact (M.e z).2)) (hf.subset (by rintro _ ⟨z, rfl⟩; exact z.1.2))]
  · refine congrArg (fun A => labels A u.data.orbit) (Set.ext fun x => ⟨fun hx => ?_, ?_⟩)
    · by_cases h : (⟨x, hx⟩ : u.data.neg) ∈ range M.e
      · obtain ⟨z, hz⟩ := h
        exact Or.inl ⟨z, congrArg Subtype.val hz⟩
      · exact Or.inr ⟨⟨_, h⟩, rfl⟩
    · rintro (⟨z, rfl⟩ | ⟨z, rfl⟩)
      exacts [(M.e z).2, z.1.2]
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨s, h⟩
    exact s.2 ⟨z, (Subtype.ext h : s.1 = M.e z).symm⟩

theorem card_orbits : Multiset.card M.orbits = Nat.card M.dom := by
  have : Finite v.data.pos := v.isBuilding.finite_pos
  rw [orbits, card_labels finite_univ, ncard_univ]

end PMatching

/-! ## 2. The invariants -/

section Inv

variable [T2Space Q] [CompactSpace Q] (hk : 3 ≤ k) (hδ : ∀ o, 0 < δ o) (hδ' : ∀ o, δ o < 2 * Real.pi)

/-- **Additional trivial cylinders** over the orbits `P s`. -/
theorem inv_plus {S : Type} [Finite S] (P : S → SFT.orbits H) (hv : v.data.top = 0) : (plus P hk hδ hv).inv = v.inv + Invariants.cyl (labels (univ : Set S) fun s => some (P s)) := by
  have hB := (plus P hk hδ hv).isBuilding
  have hV : IsClopen (range (old P hk hδ hv)) := (agree_old P hk hδ hv).emb.isClopen_range
  have h1 := (agree_old P hk hδ hv).inv_eq hB hk hδ
  rw [hv] at h1
  have hcyl : ∀ x ∈ (range (old P hk hδ hv))ᶜ, ∃ s y, cyl P hk hδ hv s y = x := fun x hx => (plus_cases x).resolve_left hx
  have h2 := hB.slab_trivial hk hδ hV.compl (fun x hx => by obtain ⟨s, y, rfl⟩ := hcyl x hx; exact isTrivialCyl_cyl' s y) (i := 0) fun _ _ => rfl
  have h3 := hB.slab_union hk hδ hV hV.compl disjoint_compl_right 0 0
  rw [union_compl_self] at h3
  refine (BuildingData.slab_univ _).symm.trans (h3.trans ?_)
  rw [h2, h1]
  congr 2
  have h4 : (plus P hk hδ hv).data.negAll ∩ (range (old P hk hδ hv))ᶜ = range fun s => cyl P hk hδ hv s pI := by
    rw [isFlat_plus.negAll]
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      obtain ⟨s, y, rfl⟩ := hcyl x hx'
      exact ⟨s, by rw [(mem_neg_cyl s y).1 hx]⟩
    · rintro ⟨s, rfl⟩
      exact ⟨(mem_neg_cyl s pI).2 rfl, fun ⟨y, hy⟩ => old_ne_cyl y s pI hy⟩
  rw [h4, ← labels_univ_comp (g := fun s => cyl P hk hδ hv s pI) fun s s' h => cyl_fst h]
  exact congrArg (labels univ) (funext fun s => orbit_pI s)

variable (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u)

/-- **The invariant of a joined building.** -/
theorem inv_join : (join hk hδ hδ' hv hu M).inv = (v.inv.1 + u.inv.1, v.inv.2.1 + M.lowOrbits, u.inv.2.2 + M.uppOrbits) := by
  rw [join, inv_stack, inv_plus, inv_plus]
  have h1 : (labels (univ : Set M.LowS) fun s => (some (M.lowP s) : OrbitsStar H)) = M.lowOrbits := congrArg (labels univ) (funext fun s => (M.lowP_spec s).symm)
  have h2 : (labels (univ : Set M.UppS) fun s => (some (M.uppP s) : OrbitsStar H)) = M.uppOrbits := congrArg (labels univ) (funext fun s => (M.uppP_spec s).symm)
  rw [h1, h2]
  refine Prod.ext ?_ rfl
  change v.inv.1 + 0 + (u.inv.1 + 0) = _
  rw [add_zero, add_zero]

/-- **The genus of a joined building**: `∑ g - c = (∑ g_v - c_v) + (∑ g_u - c_u) + #M`, where `c` is the number of the connected pieces. -/
theorem sum_genera_join : (join hk hδ hδ' hv hu M).cls.1.1.sum - Multiset.card (join hk hδ hδ' hv hu M).cls.1.1 =
    (v.cls.1.1.sum - Multiset.card v.cls.1.1) + (u.cls.1.1.sum - Multiset.card u.cls.1.1) + Nat.card M.dom := by
  have h5 : ∀ s : Multiset ℤ, (s.map fun g => 2 - 2 * g).sum = 2 * (Multiset.card s : ℤ) - 2 * s.sum := fun s => by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons g s ih => rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.sum_cons, ih]; push_cast; ring
  have key : ∀ α : Building H k δ, α.inv.1.2.1 = 2 * (Multiset.card α.cls.1.1 : ℤ) - 2 * α.cls.1.1.sum - Multiset.card α.inv.2.1 - Multiset.card α.inv.2.2 := fun α => by rw [← h5]; exact α.euler_eq
  have h1 := key (join hk hδ hδ' hv hu M)
  rw [inv_join hk hδ hδ' hv hu M] at h1
  have h2 := key v
  have h3 := key u
  have h4 := congrArg Multiset.card M.labels_pos
  have h6 := congrArg Multiset.card M.labels_neg
  rw [Multiset.card_add, M.card_orbits] at h4 h6
  simp only [Prod.fst_add, Prod.snd_add, Multiset.card_add] at h1
  push_cast at h1
  omega

/-- **`g = g_v + g_u + #M - 1`** for connected buildings. -/
theorem genus_join (cv : v.cls.IsConn) (cu : u.cls.IsConn) (c : (join hk hδ hδ' hv hu M).cls.IsConn) : (join hk hδ hδ' hv hu M).cls.1.1.sum = v.cls.1.1.sum + u.cls.1.1.sum + Nat.card M.dom - 1 := by
  have h := sum_genera_join hk hδ hδ' hv hu M
  rw [show Multiset.card _ = 1 from cv, show Multiset.card _ = 1 from cu, show Multiset.card _ = 1 from c] at h
  push_cast at h
  omega

end Inv

end Building

/-! ## 3. Finitely many pairs -/

open Building in
/-- **Finitely many pairs with a given joined class.** `S` is a set of isomorphism classes of connected buildings with one floor, such that for the invariant of each of them there is a holomorphic building, and such that every class of
`BClass H` contains only finitely many elements of `S`. Then for every class `a` only finitely many pairs `(v, u)` of elements of `S` have a partial matching `M` for which `join M` is connected with the class `a`. (For each pair the number of
the `M` is finite, `PMatching.finite`.) -/
theorem ModuliCompact.finite_join_support [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J} (hc : ModuliCompact δ) (hN : H.IsNondegenerate) (S : Set (Cl H 3 (δ.δ 0).δ)) (h0 : ∀ z ∈ S, z.out.data.top = 0)
    (h1 : ∀ z ∈ S, z.out.cls.IsConn ∧ SFT.maxHeight δ z.out.inv ≠ 0) (h2 : ∀ a : BClass H, {z ∈ S | z.out.cls = a}.Finite) (a : BClass H) (ha : a.IsConn) :
    {x : Cl H 3 (δ.δ 0).δ × Cl H 3 (δ.δ 0).δ | ∃ (hx : x.1 ∈ S) (hx' : x.2 ∈ S) (M : PMatching x.1.out x.2.out), (join le_rfl (δ.δ 0).pos (δ.δ 0).lt (h0 _ hx) (h0 _ hx') M).cls = a}.Finite := by
  have hF := hc.finite_pairs hN a.1.2.1 a.2 (a.1.1.sum + 1) (totalPeriod a.1.2.2.2)
  refine (hF.biUnion fun x _ => (h2 x.1).prod (h2 x.2)).subset ?_
  rintro ⟨z, w⟩ ⟨hz, hw, M, hM⟩
  have cv := (h1 z hz).1
  have cu := (h1 w hw).1
  have e := (inv_cls _).symm.trans (congrArg BClass.inv hM)
  rw [inv_join] at e
  have eA : z.out.inv.1.1 + w.out.inv.1.1 = a.2 := congrArg (fun t => t.1.1) e
  have em : z.out.inv.1.2.2 + w.out.inv.1.2.2 = a.1.2.1 := congrArg (fun t => t.1.2.2) e
  have eP : w.out.inv.2.2 + M.uppOrbits = a.1.2.2.2 := congrArg (fun t => t.2.2) e
  have eg := genus_join le_rfl (δ.δ 0).pos (δ.δ 0).lt (h0 _ hz) (h0 _ hw) M cv cu (hM ▸ ha)
  rw [hM] at eg
  change _ = z.out.cls.1.1.sum + w.out.cls.1.1.sum + _ - 1 at eg
  have g1 : 0 ≤ z.out.cls.1.1.sum := Multiset.sum_nonneg z.out.genera_nonneg
  have g2 : 0 ≤ w.out.cls.1.1.sum := Multiset.sum_nonneg w.out.genera_nonneg
  have m1 : ∀ α : Building H 3 (δ.δ 0).δ, α.cls.1.2.1 = α.inv.1.2.2 := fun α => congrArg (fun t => t.1.2.2) α.inv_cls
  have t1 := congrArg totalPeriod eP
  have t2 := congrArg totalPeriod M.labels_pos
  have t3 := congrArg totalPeriod M.labels_neg
  rw [totalPeriod_add] at t1 t2 t3
  have p1 := totalPeriod_nonneg w.out.inv.2.2
  have p2 := totalPeriod_nonneg M.uppOrbits
  have p3 := totalPeriod_nonneg M.lowOrbits
  refine mem_biUnion (x := (z.out.cls, w.out.cls)) ⟨⟨z.out.genera_nonneg, ?_, by rw [inv_cls]; exact (h1 z hz).2⟩, ⟨w.out.genera_nonneg, ?_, by rw [inv_cls]; exact (h1 w hw).2⟩, eA.le, ?_, ?_, ?_, ?_⟩ ⟨⟨hz, rfl⟩, hw, rfl⟩
  · rw [m1]; omega
  · rw [m1]; omega
  · have h3 : z.out.cls.1.1.sum ≤ a.1.1.sum + 1 := by omega
    exact_mod_cast h3
  · have h3 : w.out.cls.1.1.sum ≤ a.1.1.sum + 1 := by omega
    exact_mod_cast h3
  · change totalPeriod w.out.inv.2.2 ≤ _
    linarith
  · change totalPeriod z.out.inv.2.2 ≤ _ + totalPeriod w.out.inv.2.1
    linarith

end SFT
