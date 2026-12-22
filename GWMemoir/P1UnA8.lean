import GWMemoir.P1UnA7
import GWMemoir.P1UnT5

/-!
# The uniformization theorem in genus zero, and all solutions of the class `[ℙ¹]`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, for `ℙ¹`, the
class `[ℙ¹]`, three marked points and arithmetic genus zero.

The dipole potentials exist (`p1ua_main`), so the components of genus zero of a closed surface with
an almost complex structure are standard spheres.  Hence every solution of the class `[ℙ¹]` lies in
the category `Z` of the family, with no condition on the ghost components.

* **`p1ua_unif`**: the uniformization theorem in genus zero, `P1soUnif`.
* `p1ua_ghost`: the ghost components of a map of arithmetic genus zero are standard spheres;
  `p1ua_nf_iff`: the solutions are exactly the maps in normal form.
* **`p1ua_mem`**, **`p1ua_small_mem`**: every solution is isomorphic to an object of `Z`, for the
  families with `P1IjNear F.D` and for all families with small sizes.
-/

noncomputable section

namespace GWMemoir

/-- **The uniformization theorem in genus zero** (Koebe, Poincaré): a component of genus zero of a
closed surface with an almost complex structure is biholomorphic to `(S², jStd)`. -/
theorem p1ua_unif : P1soUnif := p1ut_unif p1ua_main

/-- The ghost components of a map of arithmetic genus zero are standard spheres. -/
theorem p1ua_ghost {k : ℕ} {δ : ℝ} {α : StableMap omS2 3 k δ} (hg : α.dom.arithGenus = 0) :
    P1soGhost α := p1so_ghost_of_unif p1ua_unif hg

/-- **The solutions of the class `[ℙ¹]` are exactly the maps in normal form.** -/
theorem p1ua_nf_iff {k : ℕ} (hk : 3 ≤ k) {δ : ℝ} {α : StableMap omS2 3 k δ} :
    P1soSol α ↔ P1ClsNF α ∨ P1ClsDNF α := p1so_nf_iff_of_unif p1ua_unif hk

/-- **Every solution of the class `[ℙ¹]` lies in `Z`.** -/
theorem p1ua_mem (F : P1FinFam) (hW : P1IjNear F.D) {α : StableMap omS2 3 3 F.D.d}
    (hα : P1soSol α) : ∃ β : (p1g2Cat F.D).Obj, Nonempty (α.Iso β.1) :=
  p1so_mem_of_unif p1ua_unif F hW hα

/-- **For the families with small sizes every solution of the class `[ℙ¹]` lies in `Z`.** -/
theorem p1ua_small_mem : P1faSmall fun F => ∀ α : StableMap omS2 3 3 F.D.d, P1soSol α →
    ∃ β : (p1g2Cat F.D).Obj, Nonempty (α.Iso β.1) := p1so_small_mem_of_unif p1ua_unif

end GWMemoir
