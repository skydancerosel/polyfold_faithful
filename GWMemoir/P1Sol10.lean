import GWMemoir.P1Sol9

/-!
# All solutions of the class `[ℙ¹]` lie in `Z`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12, for `ℙ¹`, the
class `[ℙ¹]`, three marked points and arithmetic genus zero.  The category `Z` of a family
`F : P1FinFam` is the full subcategory `p1g2Cat F.D` on the images of its finitely many charts.

* **`p1so_mem`**, `p1so_small_mem`: a solution whose ghost components are biholomorphic to
  `(S², jStd)` is isomorphic to an object of `Z`; for the families with `P1IjNear F.D`, and for all
  families with small sizes.
* `P1soUnif`: **the uniformization theorem in genus zero** (Koebe, Poincaré), a classical theorem
  which is stated here as a hypothesis and not proved: a closed connected surface of genus zero with
  an almost complex structure is biholomorphic to `(S², jStd)`.
* `p1so_ghost_of_unif`: under it every stable map of arithmetic genus zero satisfies the condition
  on the ghosts; **`p1so_mem_of_unif`**, `p1so_small_mem_of_unif`: then every solution is isomorphic
  to an object of `Z`; `p1so_nf_iff_of_unif`: the solutions are exactly the maps in normal form.
* `p1so_unif_std`: the statement `P1soUnif` holds on the components which are standard spheres.
-/

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace GWMemoir

/-! ## 1. Solutions with standard ghosts -/

/-- **The solutions with standard ghosts lie in `Z`.** -/
theorem p1so_mem (F : P1FinFam) (hW : P1IjNear F.D) {α : StableMap omS2 3 3 F.D.d}
    (hα : P1soSol α) (hG : P1soGhost α) : ∃ β : (p1g2Cat F.D).Obj, Nonempty (α.Iso β.1) :=
  p1so_nf_mem F hW ((p1so_nf_iff le_rfl).1 ⟨hα, hG⟩)

/-- **For families with small sizes the solutions with standard ghosts lie in `Z`.** -/
theorem p1so_small_mem : P1faSmall fun F => ∀ α : StableMap omS2 3 3 F.D.d,
    P1soSol α → P1soGhost α → ∃ β : (p1g2Cat F.D).Obj, Nonempty (α.Iso β.1) :=
  p1so_small_nf_mem.mono fun _ h α hα hG => h α ((p1so_nf_iff le_rfl).1 ⟨hα, hG⟩)

/-! ## 2. The uniformization theorem in genus zero as a hypothesis -/

/-- **The uniformization theorem in genus zero**, a classical theorem, stated and not proved here:
every component of genus zero of a closed surface with an almost complex structure is the image of
a biholomorphic parametrization by the standard sphere `(S², jStd)`. -/
def P1soUnif : Prop :=
  ∀ (m : ℕ) (X : NodalSurface m) (x : X.S),
    NodalSurface.genusOf (connectedComponent x) ⟨x, mem_connectedComponent⟩ = 0 →
      ∃ g, P1soPar X x g

/-- The statement of `P1soUnif` on a disjoint union of standard spheres. -/
theorem p1so_unif_std {m k : ℕ} {X : NodalSurface m}
    (ψ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S (NTSph k) ∞) (hψ : P1soPsiHol ψ) (x : X.S) :
    ∃ g, P1soPar X x g := by
  obtain ⟨v, z, rfl⟩ := p1soG_exists ψ x
  have h := p1soG_par hψ v
  exact ⟨_, h.smooth, h.inj, h.range_eq.trans (p1soK_eq'.1 (p1soG_comp_mk hψ v z)).symm, h.dinj,
    h.holo⟩

/-- **Under the uniformization theorem the ghosts of a map of arithmetic genus zero are standard
spheres.** -/
theorem p1so_ghost_of_unif (hU : P1soUnif) {k : ℕ} {δ : ℝ} {α : StableMap omS2 3 k δ}
    (hg : α.dom.arithGenus = 0) : P1soGhost α := fun x _ => by
  obtain ⟨g, h⟩ := hU 3 α.dom _ ((p1so_tree α.dom hg).2 (p1soK α.dom x))
  exact ⟨g, h.smooth, h.inj, h.range_eq.trans (p1so_out_comp x), h.dinj, h.holo⟩

/-- Under the uniformization theorem the solutions are exactly the maps in normal form. -/
theorem p1so_nf_iff_of_unif (hU : P1soUnif) {k : ℕ} (hk : 3 ≤ k) {δ : ℝ}
    {α : StableMap omS2 3 k δ} : P1soSol α ↔ P1ClsNF α ∨ P1ClsDNF α :=
  ⟨fun h => (p1so_nf_iff hk).1 ⟨h, p1so_ghost_of_unif hU h.genus⟩, fun h => (p1so_sol_of_nf h).1⟩

/-- **Under the uniformization theorem all solutions lie in `Z`.** -/
theorem p1so_mem_of_unif (hU : P1soUnif) (F : P1FinFam) (hW : P1IjNear F.D)
    {α : StableMap omS2 3 3 F.D.d} (hα : P1soSol α) :
    ∃ β : (p1g2Cat F.D).Obj, Nonempty (α.Iso β.1) :=
  p1so_mem F hW hα (p1so_ghost_of_unif hU hα.genus)

/-- **Under the uniformization theorem, for families with small sizes, all solutions lie in
`Z`.** -/
theorem p1so_small_mem_of_unif (hU : P1soUnif) : P1faSmall fun F =>
    ∀ α : StableMap omS2 3 3 F.D.d, P1soSol α →
      ∃ β : (p1g2Cat F.D).Obj, Nonempty (α.Iso β.1) :=
  p1so_small_mem.mono fun _ h α hα => h α hα (p1so_ghost_of_unif hU hα.genus)

/-- The hypotheses of `p1so_mem` hold for the Möbius maps on the smooth sphere. -/
theorem p1so_sol_mob (p : p1Conf3) (d : ℝ) :
    P1soSol (p1MobStableMap p d) ∧ P1soGhost (p1MobStableMap p d) :=
  p1so_sol_of_nf (Or.inl (Or.inl ⟨p, p1cls_smNF_mob p d⟩))

/-- The hypotheses of `p1so_mem` hold for the centres with one ghost and two marked points. -/
theorem p1so_sol_N (s : Fin 3) (c : p1Conf3) (d : ℝ) (hd : d < 2 * Real.pi) :
    P1soSol (p1NCentre s c d hd) ∧ P1soGhost (p1NCentre s c d hd) :=
  p1so_sol_of_nf (Or.inl (Or.inr ⟨s, c, p1cls_NNF_centre s c d hd⟩))

/-- The hypotheses of `p1so_mem` hold for the centres with one ghost and three marked points. -/
theorem p1so_sol_T {l κ : ℂ} (h : P1TripLam l κ) (c : p1Conf3) {d : ℝ} (hd : d < 2 * Real.pi) :
    P1soSol (p1TripCentreF h c hd) ∧ P1soGhost (p1TripCentreF h c hd) :=
  p1so_sol_of_nf (Or.inr (Or.inl ⟨l, κ, h, c, p1cls_TNF_centre h c hd⟩))

/-- The hypotheses of `p1so_mem` hold for the centres on the chains of three spheres. -/
theorem p1so_sol_C (m : Fin 3) (C : NTChart chain3 ntCentre3) (c : p1Conf3) :
    P1soSol (p1CCentreF (p1cdTau m) C c) ∧ P1soGhost (p1CCentreF (p1cdTau m) C c) :=
  p1so_sol_of_nf (Or.inr (Or.inr ⟨m, c, p1cls_CNF_centre m C c⟩))

end GWMemoir
