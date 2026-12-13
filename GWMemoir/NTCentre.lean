import GWMemoir.NTDomInst
import GWMemoir.P1NodeCentre

/-!
# The nodal centre on a tree of spheres

HWZ, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), Definitions 1.2–1.4
(pp. 3–4), for `Q = ℙ¹ = S²` (`omS2`, `jStd`) and a domain `T.X` which is a tree of round
spheres (`SphTree`): the normalized centre of a chart at a nodal stable map.

* `NTCentre T`: a set `main` of components, a triple `conf v ∈ Conf₃(S²)` for each component;
  the map on the component `v` is the Möbius map `p1Mob (conf v)` (degree one) for `v ∈ main`,
  the constant `e₂` otherwise (`NTCentre.u`); every nodal point goes to `e₂` (`NTCentre.node`).
* `NTCentre.fold : T.X.S → S²`, the map on the tree; **`NTCentre.contMDiff_fold`**,
  **`NTCentre.fold_holo`** (`J`-holomorphic on each component), `NTCentre.fold_nodal`,
  **`NTCentre.fold_matching`** (equal values at the two ends of a node),
  `NTCentre.mfderiv_fold_ne` (injective differential on the main components),
  **`NTCentre.area_pos`** (positive area on the main components, by `p1na_area_pos_of_holo`),
  `NTCentre.area_nonneg`.
* `NTCentre.std T main h`: the identity `p1Mob p1Std` on the main components, which carry no
  nodal point at `-e₂`.  `ntCentre2 : NTCentre sphTree2` with **`ntCentre2_fold`**:
  `ntCentre2.fold = p1NFold`; `ntCentre3 : NTCentre chain3`, the identity on the first sphere.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

/-- **A normalized nodal centre on a tree of spheres**: the Möbius map `p1Mob (conf v)` on each
component `v ∈ main`, the constant `e₂` on the other components; every nodal point goes to
`e₂`. -/
structure NTCentre {m : ℕ} (T : SphTree m) where
  main : Finset (Fin (T.k + 1))
  conf : Fin (T.k + 1) → p1Conf3
  node : ∀ vb : Fin (T.k + 1) × Bool, T.endPt vb ∈ T.X.nodalPts → vb.1 ∈ main →
    p1Mob (conf vb.1) (ntSignPt vb.2) = pt 2

namespace NTCentre

variable {m : ℕ} {T : SphTree m} (c : NTCentre T)

/-- The map on the component `v`. -/
def u (v : Fin (T.k + 1)) : S2 → S2 := if v ∈ c.main then p1Mob (c.conf v) else fun _ => pt 2

lemma u_main {v : Fin (T.k + 1)} (hv : v ∈ c.main) : c.u v = p1Mob (c.conf v) := if_pos hv

lemma u_ghost {v : Fin (T.k + 1)} (hv : v ∉ c.main) : c.u v = fun _ => pt 2 := if_neg hv

theorem contMDiff_u (v : Fin (T.k + 1)) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (c.u v) := by
  by_cases hv : v ∈ c.main
  · rw [c.u_main hv]; exact contMDiff_p1Mob_left _
  · rw [c.u_ghost hv]; exact contMDiff_const

/-- The map on each component is holomorphic. -/
theorem u_holo (v : Fin (T.k + 1)) (y : S2) (w : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (c.u v) y (jStdMap y w) =
      jStdMap (c.u v y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (c.u v) y w) := by
  by_cases hv : v ∈ c.main
  · rw [c.u_main hv]; exact (p1Mob_holo _ y w).symm
  · rw [c.u_ghost hv, mfderiv_const]
    exact (map_zero (jStdMap _)).symm

/-- The nodal points of each component go to `e₂`. -/
theorem u_endPt (vb : Fin (T.k + 1) × Bool) (h : T.endPt vb ∈ T.X.nodalPts) :
    c.u vb.1 (ntSignPt vb.2) = pt 2 := by
  by_cases hv : vb.1 ∈ c.main
  · rw [c.u_main hv]; exact c.node vb h hv
  · rw [c.u_ghost hv]

/-- **The map on the tree.** -/
def fold : T.X.S → S2 := fun y => c.u (NTSph.proj T.k y).1 (NTSph.proj T.k y).2

@[simp] lemma fold_comp_apply (v : Fin (T.k + 1)) (z : S2) :
    c.fold (NTSph.comp T.k v z) = c.u v z := by
  simp only [fold, NTSph.proj_comp]

lemma fold_comp (v : Fin (T.k + 1)) : c.fold ∘ NTSph.comp T.k v = c.u v :=
  funext (c.fold_comp_apply v)

theorem contMDiff_fold : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ c.fold := by
  intro y
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
  rw [NTSph.contMDiffAt_comp_iff, c.fold_comp]
  exact c.contMDiff_u v z

theorem mfderiv_fold (v : Fin (T.k + 1)) (z : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) c.fold (NTSph.comp T.k v z) : E2 →L[ℝ] E2) =
      mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (c.u v) z := by
  rw [NTSph.mfderiv_comp_eq, c.fold_comp]

/-- **The map on the tree is `J`-holomorphic.** -/
theorem fold_holo (x : T.X.S) (w : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) c.fold x (T.X.j.J x w) =
      jStdMap (c.fold x) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) c.fold x w) := by
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp x
  change mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) c.fold (NTSph.comp T.k v z)
      ((NTSph.ntJ T.k).J (NTSph.comp T.k v z) w) = _
  rw [NTSph.ntJ_comp, c.mfderiv_fold, c.fold_comp_apply]
  exact c.u_holo v z w

/-- **The nodal points go to `e₂`.** -/
theorem fold_nodal {x : T.X.S} (hx : x ∈ T.X.nodalPts) : c.fold x = pt 2 := by
  obtain ⟨vb, rfl⟩ := T.exists_endPt_of_nodal hx
  rw [SphTree.endPt, c.fold_comp_apply]
  exact c.u_endPt vb hx

/-- **Matching at the nodes.** -/
theorem fold_matching {x y : T.X.S} (h : s(x, y) ∈ T.X.nodes) : c.fold x = c.fold y := by
  rw [c.fold_nodal ⟨_, h, Sym2.mem_mk_left x y⟩, c.fold_nodal ⟨_, h, Sym2.mem_mk_right x y⟩]

/-- The map is constant `e₂` on the components off `main`. -/
theorem fold_ghost {v : Fin (T.k + 1)} (hv : v ∉ c.main) (z : S2) :
    c.fold (NTSph.comp T.k v z) = pt 2 := by
  rw [c.fold_comp_apply, c.u_ghost hv]

/-- The differential is injective on the main components. -/
theorem mfderiv_fold_ne {v : Fin (T.k + 1)} (hv : v ∈ c.main) (z : S2) {w : E2} (hw : w ≠ 0) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) c.fold (NTSph.comp T.k v z) w ≠ 0 := by
  rw [c.mfderiv_fold, c.u_main hv]
  exact p1Mob_mfderiv_ne _ z hw

/-- **The area on each main component is positive.** -/
theorem area_pos {v : Fin (T.k + 1)} (hv : v ∈ c.main) (z : S2) :
    0 < T.X.area omS2 c.fold (NTSph.comp T.k v z) :=
  p1na_area_pos_of_holo T.X c.fold _
    (fun y _ => (c.contMDiff_fold y).of_le (by simp))
    (fun y _ w => c.fold_holo y w)
    ⟨_, mem_connectedComponent, fun _ hw => c.mfderiv_fold_ne hv z hw⟩

theorem area_nonneg (x : T.X.S) : 0 ≤ T.X.area omS2 c.fold x :=
  p1sm_area_nonneg_of_holo T.X c.fold c.fold_holo x

/-! ## The identity on the main components -/

/-- **The identity on the main components** (no nodal point at `-e₂` there), the constant `e₂`
on the others. -/
def std (T : SphTree m) (main : Finset (Fin (T.k + 1)))
    (h : ∀ v ∈ main, T.endPt (v, false) ∉ T.X.nodalPts) : NTCentre T where
  main := main
  conf _ := p1Std
  node vb hn hv := by
    obtain ⟨v, b⟩ := vb
    cases b
    · exact absurd hn (h v hv)
    · exact p1Mob_std _

@[simp] lemma std_main (main : Finset (Fin (T.k + 1)))
    (h : ∀ v ∈ main, T.endPt (v, false) ∉ T.X.nodalPts) : (std T main h).main = main := rfl

lemma std_u_main {main : Finset (Fin (T.k + 1))}
    {h : ∀ v ∈ main, T.endPt (v, false) ∉ T.X.nodalPts} {v : Fin (T.k + 1)} (hv : v ∈ main) :
    (std T main h).u v = id :=
  ((std T main h).u_main hv).trans (funext p1Mob_std)

end NTCentre

/-- The nodal points of a tree are the points `endPt (par j, sgn j)` and `endPt (j + 1, e₂)`. -/
theorem nt_endPt_nodal_iff {m : ℕ} (T : SphTree m) (vb : Fin (T.k + 1) × Bool) :
    T.endPt vb ∈ T.X.nodalPts ↔ ∃ j, vb = (T.par j, T.sgn j) ∨ vb = (j.succ, true) := by
  rw [SphTree.mem_nodalPts_iff]
  constructor
  · rintro ⟨j, a, h⟩
    rw [SphTree.endPt_inj] at h
    cases a
    exacts [⟨j, Or.inl h⟩, ⟨j, Or.inr h⟩]
  · rintro ⟨j, h | h⟩
    · exact ⟨j, false, by rw [h]; rfl⟩
    · exact ⟨j, true, by rw [h]; rfl⟩

/-- **The centre of the ghost-bubble charts on `sphTree2`**: the identity on the first sphere,
`e₂` on the second. -/
def ntCentre2 : NTCentre sphTree2 :=
  NTCentre.std sphTree2 {0} fun v hv hn => by
    obtain ⟨j, h | h⟩ := (nt_endPt_nodal_iff sphTree2 (v, false)).1 hn <;>
      simp only [Prod.mk.injEq] at h
    · exact absurd h.2 (by simp [sphTree2])
    · exact absurd h.2 (by decide)

/-- **The centre on `sphTree2` is `p1NFold`.** -/
theorem ntCentre2_fold : ntCentre2.fold = p1NFold := by
  funext x
  change S2 ⊕ S2 at x
  rcases x with y | y
  · exact congrFun (NTCentre.std_u_main (Finset.mem_singleton_self 0)) y
  · exact ntCentre2.fold_ghost (v := 1) (by decide) y

/-- The centre on the chain of three spheres: the identity on the first sphere `A`, `e₂` on
`B` and `C`. -/
def ntCentre3 : NTCentre chain3 :=
  NTCentre.std chain3 {0} fun v hv hn => by
    rw [Finset.mem_singleton] at hv
    subst hv
    obtain ⟨j, h | h⟩ := (nt_endPt_nodal_iff chain3 (0, false)).1 hn <;>
      fin_cases j <;> exact absurd h (by decide)

theorem ntCentre3_main : ntCentre3.main = {0} := rfl

end GWMemoir
