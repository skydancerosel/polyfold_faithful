import SFT.Hamiltonian.FaceBlockBuildings
import SFT.Invariance.FaceEquation
import SFT.Invariance.MarkedBlock

/-!
# The gluing relation of two floors

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.4; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4.

One relation of the orientations at a building with two floors and at the floors. No perturbation, no index, no connectedness and no condition on nodes occurs in it, and the building need not be a solution; the parts are the floors, each with one shift. The boundary orientation at two rigid curves and the one at a rigid curve and a
rigid block are special cases.

* `RestrictsToFloor`: a relation of vectors is the restriction of forms to the floor `s`, up to an isomorphism of this floor with the building over the other object;
* **`IsFloorGerm`**: a germ of variations of `join M` whose two parts are the lower floor `v` and the upper floor `u`;
* **`IsGluedFloors`**: `o(x, e) = (-1)^j h ∧ (o(x_u, d') ⊕ o(x_v, d) ⊕ (1 ⊗ 1*))`, `j ≡ 1 + ind T_u + m`, `(-1)^m = faceSign`, for all buildings `v`, `u` with one floor in a given class, all partial matchings, and all smooth objects.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT

open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle
open SFT.Fredholm (Ambient)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {par : orbits H → ZMod 2} {bp : orbits H → Q} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}

/-- **The relation `Rel` is the restriction to the floor `s`**: up to an isomorphism `f` of the floor `s`, without its trivial cylinders, of the building over `y` with the building over `y'`, every vector over `y` is related to a vector over `y'` whose form is the restriction to this floor. -/
def RestrictsToFloor {x x' : R.S.A.Obj} (T : ChartTriv R x) (T' : ChartTriv R x') (y y' : R.S.A.Obj) (s : ℕ) (Rel : R.S.A.W → R.S.A.W → Prop) : Prop :=
  ∃ (hs : s ≤ (T.bld y).data.top) (f : ((T.bld y).floorBlock hs).Iso (T'.bld y')), ∀ w : R.S.A.P ⁻¹' {y}, ∃ w' : R.S.A.P ⁻¹' {y'}, Rel w w' ∧ T'.form y' w' = f.act 0 (partForm ((T.bld y).isPart_floorPart hs) (T.form y w))

/-- **A germ of variations of a joined building whose two parts are the floors.** `x` lies over `join M`, with the floors `v` (below) and `u` (above); `bv`, `bu` are the two parts, over `v` and `u`; near `0` the part `bv` (`bu`) of a variation is the lower (upper) floor of the varied building, with the restriction of the forms; the
maps `n_y` are `0` on the forms which vanish on the trivial cylinders. The floors `v`, `u` have no component which is a trivial cylinder. No perturbation occurs. The trivial cylinders of `join M` are holomorphic. -/
structure IsFloorGerm {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u) {x : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) {𝒥 : Type} {xb : 𝒥 → R.S.A.X.PObj.Level 1} (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b)))
    {Y : Type} {G : Y → ScBanach} (𝔤 : VarGerm R.S.A x xb G) (bv bu : 𝒥) : Prop where
  nv : ∀ z, ¬ v.data.IsTrivialCyl z
  nu : ∀ z, ¬ u.data.IsTrivialCyl z
  ne : bu ≠ bv
  all : ∀ b, b = bu ∨ b = bv
  iso : Nonempty (Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (T.bld (R.S.A.X.PObj.levelVal 1 x)))
  isov : Nonempty (Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv))))
  isou : Nonempty (Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu))))
  low : ∀ᶠ w in 𝓝 (0 : 𝔤.V 0), RestrictsToFloor T (Tb bv) (𝔤.pt w) (𝔤.ptb bv w) 0 fun a a' => ((𝔤.cb bv) a').2 = 𝔤.n bv w (𝔤.c a).2
  upp : ∀ᶠ w in 𝓝 (0 : 𝔤.V 0), RestrictsToFloor T (Tb bu) (𝔤.pt w) (𝔤.ptb bu w) 1 fun a a' => ((𝔤.cb bu) a').2 = 𝔤.n bu w (𝔤.c a).2
  value : ∀ᶠ w in 𝓝 (0 : 𝔤.V 0), ∀ a : R.S.A.P ⁻¹' {𝔤.pt w}, VanishesOnCyl (Forms.up _ (T.form _ a)) → ∀ y, 𝔤.nY y w (𝔤.c a.1).2 = 0

section Coordinates

variable {hF : R.S.A.E.IsScFredholmSectionFunctor R.F}

variable (par) in
/-- **The gluing relation of two floors**, for floors in a class `Cls`. Let `v` (below) and `u` (above) have one floor, with any index, connected or not; let `M` be any partial matching, the empty one included, and `d`, `d'` decorations which fit to `M`. Then for each germ of variations whose parts are the floors there are isomorphisms `f_v`, `f_u` of
the floors with the buildings over the parts, and a decoration `e` with the free ends in the order `P_u P_v'`, `N_u' N_v`, such that the orientations `o(x, e)`, `o(x_u, d')`, `o(x_v, d)` satisfy the equation `IsFaceEquation` with the sign `(-1)^j`, `j ≡ 1 + ind S_u + m`, `(-1)^m = faceSign`, in all coordinates `𝔉` at the face, for
all related operators `S ∈ Lin(∂̄_J̃, x)`, `S_b ∈ Lin(∂̄_J̃, x_b)`.

The class `Cls` is all buildings with one floor (`fun _ => True`), or those without nodes (`Building.IsSmoothFloor`).

The building over `x` **need not be a solution**, and no solution occurs in the statement: the relation at a building with nodes is found from the one at buildings near it without nodes, and these are in general not solutions. The coordinates and the related operators are premises; at the solutions they exist. -/
def IsGluedFloors (Cls : Building H 3 (δ.δ 0).δ → Prop) (o : DecoOrientation hF bp) : Prop :=
  ∀ {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0), Cls v → Cls u → ∀ (M : PMatching v u) (d : Deco bp v) (d' : Deco bp u), Fits M d d' →
    ∀ {x : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) {𝒥 : Type} [Fintype 𝒥] {xb : 𝒥 → R.S.A.X.PObj.Level 1} (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b)))
      {Y : Type} {G : Y → ScBanach} (𝔤 : PartGerm R.S.A R.F x xb G) {bv bu : 𝒥} (hg : IsFloorGerm hv hu M T Tb 𝔤.toVarGerm bv bu),
        ∃ (fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))) (fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))) (e : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))),
          e.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = (freeNeg M d').map u.data.orbit ++ d.N.map v.data.orbit ∧ e.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = d'.P.map u.data.orbit ++ (freePos M d).map v.data.orbit ∧
            ∀ (hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet)
              (honto : 𝔤.Onto) (ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hys v = t) (h0 : ∀ v, 𝔤.dg hys v = 0 → ∀ b, 𝔤.dgb hyb b v = 0) (h : ↥(𝔤.point hys).T) (𝔉 : FaceBlock (𝔤.blockData hys hyb honto ρ hρ h0) h) (hc : (𝔤.blockData hys hyb honto ρ hρ h0).constVec = ⊥),
              (∀ (α : R.S.A.X.PObj.tangentFiber x) (t : ↥(𝔤.point hys).T), t.1 = chartVec 𝔤.c.isChart α.1 → 0 < ρ t → ¬ R.S.A.X.PObj.IsInwardVec (R.S.A.X.PObj.levelVal 1 x) α.1) →
              ∀ (S : ↥(𝔤.point hys).T →L[ℝ] ↥(𝔤.point hys).K) (hS : S ∈ (𝔤.point hys).linSet R.F) (Sb : ∀ b, ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K) (hSb : ∀ b, Sb b ∈ (𝔤.pointb hyb b).linSet R.F), (𝔤.blockData hys hyb honto ρ hρ h0).Related S (ContinuousLinearMap.piMap Sb) →
                ∃ j m : ℕ, (-1 : ℚ) ^ m = faceSign M d d' par ∧ Even (j + (1 + Orientation.par (ptOpr hF.2 (𝔤.pointb hyb bu) (hSb bu)) + m)) ∧
                  Orientation.IsFaceEquation (𝔉.a₂ hg.ne hg.all) (𝔉.g₂ hg.ne hg.all) (𝔉.isIso_opC hc) (readOr hF.2 hys (o x T e hys) hS) (readOr hF.2 (hyb bu) (o (xb bu) (Tb bu) (d'.map fu) (hyb bu)) (hSb bu)) (readOr hF.2 (hyb bv) (o (xb bv) (Tb bv) (d.map fv) (hyb bv)) (hSb bv)) j

end Coordinates

end SFT
