import GWMemoir.NodeSaProp312
import GWMemoir.Torus4NodeRel

/-!
# The domains of the ghost-bubble charts of `Z_{0,3}(ℙ¹)`: forgetting a stabilization point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.2–1.4
(pp. 3–4), Definition 3.1 (stabilizations, p. 63) and §2.1 (the glued surfaces `S_a`, p. 13),
for the three boundary strata `D_{ij}` of the three-pointed degree-one maps into `ℙ¹ = S²`: a
main sphere carrying one marked point `z_k` and the node, and a ghost sphere carrying the other
two marked points `z_i, z_j` and the node.

The main sphere has two special points, so the domain is not stable; the memoir adds a
stabilization point `σ` on it (Definition 3.1) and works on the stabilized domain, whose
objects forget `σ`.  The stabilized domain is `twoSpheres` (`GWMemoir.NodalPair`): the first
sphere is the main one, with the special points `e₀ = z_k`, `e₁ = σ` and the nodal point `e₂`,
the second sphere is the ghost, with `e₀ = z_i`, `e₁ = z_j` and the nodal point `e₂`.  Its glued
surfaces are the four-pointed spheres `nodeSa_surf a` of `GWMemoir.NodeSaSphere`.

## What is formalized

* `NodalSurface.forgetMarked X ι`: the marked points `i ↦ z_{ι(i)}` for an embedding
  `ι : Fin n ↪ Fin m` (the points outside the range of `ι` are forgotten);
  `special_forgetMarked_subset`; `forgetMarked_comp_perm`: forgetting after relabelling.
* `StableMap.forgetMarked α ι h`: the stable map on the domain with fewer marked points, given
  the positivity of the area on the components which have become unstable.
* `p1NLab s : Fin 3 ↪ Fin 4`, `s : Fin 3`: the labels of the three strata.  The stratum `s` has
  the marked point `z_{3-s}` (in the memoir's numbering `1, 2, 3`) on the main sphere:
  `s = 0` is `12|3`, `s = 1` is `13|2`, `s = 2` is `23|1`.  `p1NPerm s`, `p1NLab_eq`: the three
  labellings differ by a permutation of `{1, 2, 3}`, so that all the data on the stabilized
  domain are shared (`p1NDom0_eq_relabel`, `p1NDomSa_eq_relabel`).
* **`p1NDom0 s`**: the nodal domain `(S² ⊔ S², z₁, z₂, z₃, {e₂ ∼ e₂})`, and
  **`p1NDomSa s a`**: the glued surface `S_a` with its three marked points, `0 < |a| < 1/2`.
* `p1NDomSa_not_unstable`: `S_a` with three marked points is stable; `p1NDom0_not_unstable_inr`:
  so is the ghost sphere of the nodal domain; **`p1NDom0_special_inl`**: the main sphere
  carries the two special points `e₀` and `e₂` only, so its area has to be positive
  (`p1NDom0_main_ncard`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

/-! ## 1. Forgetting marked points -/

namespace NodalSurface

variable {m n : ℕ}

/-- **The marked points `i ↦ z_{ι(i)}`** for `ι : Fin n ↪ Fin m`: the surface, its complex
structure and its nodal pairs are kept, the marked points outside the range of `ι` are
forgotten. -/
def forgetMarked (X : NodalSurface m) (ι : Fin n ↪ Fin m) : NodalSurface n where
  S := X.S
  j := X.j
  marked := ι.trans X.marked
  nodes := X.nodes
  finite_nodes := X.finite_nodes
  not_diag := X.not_diag
  disjoint := X.disjoint
  marked_not_nodal i := X.marked_not_nodal (ι i)
  connected := X.connected

@[simp] lemma forgetMarked_marked (X : NodalSurface m) (ι : Fin n ↪ Fin m) (i : Fin n) :
    (X.forgetMarked ι).marked i = X.marked (ι i) := rfl

lemma forgetMarked_nodes (X : NodalSurface m) (ι : Fin n ↪ Fin m) :
    (X.forgetMarked ι).nodes = X.nodes := rfl

/-- The special points of the surface with fewer marked points are special points. -/
theorem special_forgetMarked_subset (X : NodalSurface m) (ι : Fin n ↪ Fin m) :
    (X.forgetMarked ι).special ⊆ X.special := by
  rintro x (⟨i, rfl⟩ | h)
  · exact Or.inl ⟨ι i, rfl⟩
  · exact Or.inr h

/-- The special points: the marked points kept, and the nodal points. -/
theorem special_forgetMarked (X : NodalSurface m) (ι : Fin n ↪ Fin m) :
    (X.forgetMarked ι).special = range (X.marked ∘ ι) ∪ {x | ∃ p ∈ X.nodes, x ∈ p} := rfl

/-- **Forgetting after a relabelling of the kept points**: the marked points `i ↦ z_{ι(τ(i))}`
are those of `forgetMarked ι`, relabelled by `τ`. -/
theorem forgetMarked_comp_perm (X : NodalSurface m) (ι : Fin n ↪ Fin m)
    (τ : Equiv.Perm (Fin n)) :
    X.forgetMarked (τ.toEmbedding.trans ι) = (X.forgetMarked ι).relabelMarked τ := rfl

end NodalSurface

section StableForget

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m n k : ℕ} {δ : ℝ}

/-- **The stable map with marked points forgotten** (Memoir Definition 3.1: the objects forget
the stabilization points).  The map, its regularity and its areas are those of `α`; the
components which are no longer stable have to carry positive area. -/
def StableMap.forgetMarked (α : StableMap om m k δ) (ι : Fin n ↪ Fin m)
    (h : ∀ x, (α.dom.forgetMarked ι).IsUnstableComponent x → 0 < α.dom.area om α.u x) :
    StableMap om n k δ where
  dom := α.dom.forgetMarked ι
  u := α.u
  continuous := α.continuous
  nodal := α.nodal
  regular := α.regular
  matching := α.matching
  area_nonneg := α.area_nonneg
  stable := h

@[simp] lemma StableMap.forgetMarked_u (α : StableMap om m k δ) (ι : Fin n ↪ Fin m)
    (h : ∀ x, (α.dom.forgetMarked ι).IsUnstableComponent x → 0 < α.dom.area om α.u x) :
    (α.forgetMarked ι h).u = α.u := rfl

lemma StableMap.forgetMarked_dom (α : StableMap om m k δ) (ι : Fin n ↪ Fin m)
    (h : ∀ x, (α.dom.forgetMarked ι).IsUnstableComponent x → 0 < α.dom.area om α.u x) :
    (α.forgetMarked ι h).dom = α.dom.forgetMarked ι := rfl

end StableForget

/-! ## 2. The three labellings -/

/-- The labels of the stratum `s` as a function: the positions in `markedTwo`
(`0 = e₀` of the main sphere, `1 = e₁ = σ` of the main sphere, `2, 3 = e₀, e₁` of the ghost) of
the marked points `z₁, z₂, z₃`. -/
def p1NLabFun : Fin 3 → Fin 3 → Fin 4 := ![![2, 3, 0], ![2, 0, 3], ![0, 2, 3]]

lemma p1NLabFun_injective (s : Fin 3) : Injective (p1NLabFun s) := by
  intro i j h
  fin_cases s <;> fin_cases i <;> fin_cases j <;> simp [p1NLabFun] at h ⊢

/-- **The labelling of the stratum `s`**: `s = 0` is `12|3` (the ghost carries `z₁, z₂`, the
main sphere `z₃`), `s = 1` is `13|2`, `s = 2` is `23|1`.  The position `1` (the stabilization
point `σ = e₁` of the main sphere) is not in the range. -/
def p1NLab (s : Fin 3) : Fin 3 ↪ Fin 4 := ⟨p1NLabFun s, p1NLabFun_injective s⟩

lemma p1NLab_ne_one (s : Fin 3) (i : Fin 3) : p1NLab s i ≠ 1 := by
  fin_cases s <;> fin_cases i <;> simp [p1NLab, p1NLabFun]

/-- The label on the main sphere: `z_{3-s}`, the index `2 - s` of `Fin 3`. -/
def p1NMain : Fin 3 → Fin 3 := ![2, 1, 0]

/-- The two labels on the ghost sphere, in increasing order. -/
def p1NGhost : Fin 3 → Fin 2 → Fin 3 := ![![0, 1], ![0, 2], ![1, 2]]

lemma p1NLab_main (s : Fin 3) : p1NLab s (p1NMain s) = 0 := by
  fin_cases s <;> simp [p1NLab, p1NLabFun, p1NMain]

lemma p1NLab_ghost0 (s : Fin 3) : p1NLab s (p1NGhost s 0) = 2 := by
  fin_cases s <;> simp [p1NLab, p1NLabFun, p1NGhost]

lemma p1NLab_ghost1 (s : Fin 3) : p1NLab s (p1NGhost s 1) = 3 := by
  fin_cases s <;> simp [p1NLab, p1NLabFun, p1NGhost]

lemma p1NGhost_ne (s : Fin 3) : p1NGhost s 0 ≠ p1NGhost s 1 := by
  fin_cases s <;> simp [p1NGhost]

lemma p1NMain_ne_ghost (s : Fin 3) (i : Fin 2) : p1NMain s ≠ p1NGhost s i := by
  fin_cases s <;> fin_cases i <;> simp [p1NMain, p1NGhost]

/-- The permutation of `{1, 2, 3}` carrying the labelling `12|3` to the labelling `s`. -/
def p1NPerm : Fin 3 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl _, Equiv.swap 1 2, (Equiv.swap 0 2).trans (Equiv.swap 0 1)]

/-- **The three labellings differ by a permutation**: `p1NLab s = p1NLab 0 ∘ p1NPerm s`. -/
theorem p1NLab_eq (s : Fin 3) : p1NLab s = (p1NPerm s).toEmbedding.trans (p1NLab 0) := by
  ext i
  fin_cases s <;> fin_cases i <;> rfl

/-! ## 3. The domains -/

/-- **The nodal domain of the stratum `s`**: `twoSpheres` with the stabilization point `e₁` of
the main sphere forgotten and the three marked points labelled by `p1NLab s`. -/
def p1NDom0 (s : Fin 3) : NodalSurface 3 := twoSpheres.forgetMarked (p1NLab s)

/-- **The glued surface `S_a` of the stratum `s`**, `0 < |a| < 1/2`: the sphere `nodeSa_surf a`
with the image of the stabilization point forgotten. -/
def p1NDomSa (s : Fin 3) (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) : NodalSurface 3 :=
  (nodeSa_surf a ha0 ha).forgetMarked (p1NLab s)

/-- The nodal domains of the three strata are relabellings of the one of `12|3`. -/
theorem p1NDom0_eq_relabel (s : Fin 3) : p1NDom0 s = (p1NDom0 0).relabelMarked (p1NPerm s) := by
  unfold p1NDom0
  rw [p1NLab_eq s]
  rfl

/-- The glued surfaces of the three strata are relabellings of those of `12|3`. -/
theorem p1NDomSa_eq_relabel (s : Fin 3) (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    p1NDomSa s a ha0 ha = (p1NDomSa 0 a ha0 ha).relabelMarked (p1NPerm s) := by
  unfold p1NDomSa
  rw [p1NLab_eq s]
  rfl

lemma p1NDom0_marked_main (s : Fin 3) :
    (p1NDom0 s).marked (p1NMain s) = (Sum.inl (pt 0) : S22) := by
  change markedTwo (p1NLab s (p1NMain s)) = _
  rw [p1NLab_main]; rfl

lemma p1NDom0_marked_ghost0 (s : Fin 3) :
    (p1NDom0 s).marked (p1NGhost s 0) = (Sum.inr (pt 0) : S22) := by
  change markedTwo (p1NLab s (p1NGhost s 0)) = _
  rw [p1NLab_ghost0]; rfl

lemma p1NDom0_marked_ghost1 (s : Fin 3) :
    (p1NDom0 s).marked (p1NGhost s 1) = (Sum.inr (pt 1) : S22) := by
  change markedTwo (p1NLab s (p1NGhost s 1)) = _
  rw [p1NLab_ghost1]; rfl

lemma p1NDomSa_marked_main (s : Fin 3) (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    (p1NDomSa s a ha0 ha).marked (p1NMain s) = pt 0 := by
  change nodeSa_marked a (p1NLab s (p1NMain s)) = _
  rw [p1NLab_main]; rfl

lemma p1NDomSa_marked_ghost0 (s : Fin 3) (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    (p1NDomSa s a ha0 ha).marked (p1NGhost s 0) = pt 2 := by
  change nodeSa_marked a (p1NLab s (p1NGhost s 0)) = _
  rw [p1NLab_ghost0]; rfl

lemma p1NDomSa_marked_ghost1 (s : Fin 3) (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    (p1NDomSa s a ha0 ha).marked (p1NGhost s 1) =
      nodeU_chart.symm (nodeSa_kappa (nodeSa_c a)) := by
  change nodeSa_marked a (p1NLab s (p1NGhost s 1)) = _
  rw [p1NLab_ghost1]; rfl

/-! ## 4. Stability of the components -/

/-- **`S_a` with three marked points is stable.** -/
theorem p1NDomSa_not_unstable (s : Fin 3) (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    (x : (p1NDomSa s a ha0 ha).S) : ¬ (p1NDomSa s a ha0 ha).IsUnstableComponent x := by
  have hC : connectedComponent x = univ :=
    PreconnectedSpace.connectedComponent_eq_univ (X := S2) x
  have hsp : (p1NDomSa s a ha0 ha).special ∩ connectedComponent x =
      (range ((p1NDomSa s a ha0 ha).marked) : Set S2) := by
    rw [hC, inter_univ]
    ext y
    exact ⟨fun h => h.elim id fun ⟨_, hp, _⟩ => absurd hp (Set.notMem_empty _), Or.inl⟩
  have h3 : ((p1NDomSa s a ha0 ha).special ∩ connectedComponent x).ncard = 3 := by
    rw [hsp]
    exact (ncard_range_of_injective (p1NDomSa s a ha0 ha).marked.injective).trans (by simp)
  rintro (⟨_, h⟩ | ⟨_, h⟩)
  · omega
  · rw [h, ncard_empty] at h3; omega

lemma p1NDom0_special_finite (s : Fin 3) : (p1NDom0 s).special.Finite :=
  twoSpheres_special_finite.subset (twoSpheres.special_forgetMarked_subset _)

/-- **The ghost sphere of the nodal domain is stable**: it carries two marked points and the
nodal point. -/
theorem p1NDom0_not_unstable_inr (s : Fin 3) (y : S2) :
    ¬ (p1NDom0 s).IsUnstableComponent (Sum.inr y : S22) := by
  refine (p1NDom0 s).not_unstable_of_three (p1NDom0_special_finite s) _ (Sum.inr (pt 0))
    (Sum.inr (pt 1)) (Sum.inr (pt 2)) (inr_pt_ne (by decide)) (inr_pt_ne (by decide))
    (inr_pt_ne (by decide)) ⟨Or.inl ⟨p1NGhost s 0, p1NDom0_marked_ghost0 s⟩,
      inr_mem_connectedComponent y _⟩
    ⟨Or.inl ⟨p1NGhost s 1, p1NDom0_marked_ghost1 s⟩, inr_mem_connectedComponent y _⟩
    ⟨Or.inr ⟨_, rfl, Sym2.mem_mk_right _ _⟩, inr_mem_connectedComponent y _⟩

/-- **The special points of the main sphere of the nodal domain**: the marked point `e₀` and
the nodal point `e₂`.  The stabilization point `e₁` is not special. -/
theorem p1NDom0_special_inl (s : Fin 3) (y : S2) :
    (p1NDom0 s).special ∩ connectedComponent (Sum.inl y : S22) =
      {(Sum.inl (pt 0) : S22), Sum.inl (pt 2)} := by
  have hC : connectedComponent (Sum.inl y : S22) = range Sum.inl := connectedComponent_inl y
  ext x
  constructor
  · rintro ⟨hx, hxc⟩
    have hxc' : x ∈ range (Sum.inl : S2 → S22) := hC ▸ hxc
    obtain ⟨z, rfl⟩ := hxc'
    rcases hx with ⟨i, hi⟩ | ⟨p, hp, hxp⟩
    · have hi' : markedTwo (p1NLab s i) = Sum.inl z := hi
      have h1 := p1NLab_ne_one s i
      generalize p1NLab s i = l at hi' h1
      fin_cases l
      · left; exact hi'.symm
      · exact absurd rfl h1
      · exact absurd hi' Sum.inr_ne_inl
      · exact absurd hi' Sum.inr_ne_inl
    · obtain rfl : p = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hp
      rcases Sym2.mem_iff.1 hxp with h | h
      · right; exact h
      · exact absurd h Sum.inl_ne_inr
  · rintro (rfl | rfl)
    · exact ⟨Or.inl ⟨p1NMain s, p1NDom0_marked_main s⟩, inl_mem_connectedComponent y _⟩
    · exact ⟨Or.inr ⟨_, rfl, Sym2.mem_mk_left _ _⟩, inl_mem_connectedComponent y _⟩

/-- The main sphere of the nodal domain carries exactly two special points. -/
theorem p1NDom0_main_ncard (s : Fin 3) (y : S2) :
    ((p1NDom0 s).special ∩ connectedComponent (Sum.inl y : S22)).ncard = 2 := by
  rw [p1NDom0_special_inl]
  exact Set.ncard_pair (inl_pt_ne (by decide))

end GWMemoir
