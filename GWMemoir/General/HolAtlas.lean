import GWMemoir.SectionSpaces
import GWMemoir.P1Sol2

/-!
# Holomorphic atlases along a map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, p. 66 (the semi-norms of
`H^{3,δ₀}_c(S, u^*TQ)`).

For a map `u : S → Q` on a nodal surface: around the points off the nodes holomorphic discs
`ψ : D → cl(U)`, around the nodal points holomorphic polar coordinates, and over each of them a
smooth chart of `Q` which contains the image; at the two points of a nodal pair the chart of `Q` is
the same.  The disc coordinate `z`, `|z| ≤ 2`, is placed in the strip `ℝ × (0, 1)` by
`z = 4 (s + i (t - 1/2))`, so that `|z| ≤ 1` is `r ≤ 1/4` and the cut-off `discCut` is supported in
`|z| ≤ √2`.

* `HolAtlas X u`: these data; `HolAtlas.discPt`, `HolAtlas.neckPt`: the parametrizations.
* `HolAtlas.discRep`, `HolAtlas.neckConst`, `HolAtlas.neckRep`: the local representatives of a
  section, `HolAtlas.blocks` the space of the tuples, `HolAtlas.IsRep` the relation between them.
-/

set_option autoImplicit false

open scoped Manifold ContDiff Topology
open Set Function Filter Module
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ}

/-- The disc coordinate `z = 4 (s + i (t - 1/2))` of the strip coordinate `p = (s, t)`. -/
def stripDisc (p : ℝ × ℝ) : ℂ := 4 * ((p.1 : ℂ) + ((p.2 - 1 / 2 : ℝ) : ℂ) * Complex.I)

lemma norm_stripDisc_sq (p : ℝ × ℝ) :
    ‖stripDisc p‖ ^ 2 = 16 * (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2) := by
  rw [stripDisc, norm_mul, mul_pow, Complex.sq_norm (_ + _), Complex.normSq_add_mul_I]
  norm_num

lemma norm_stripDisc_le_two {p : ℝ × ℝ} (hp : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 1 / 4) :
    ‖stripDisc p‖ ≤ 2 := by
  have h := norm_stripDisc_sq p
  nlinarith [norm_nonneg (stripDisc p)]

/-- The nodal points `|D|`. -/
def nodalPts (X : NodalSurface m) : Set X.S := {x | ∃ p ∈ X.nodes, x ∈ p}

theorem finite_nodalPts (X : NodalSurface m) : (nodalPts X).Finite := by
  have h : nodalPts X = ⋃ p ∈ X.nodes, {x | x ∈ p} := by ext x; simp [nodalPts]
  rw [h]
  refine X.finite_nodes.biUnion fun p _ => ?_
  induction p using Sym2.inductionOn with
  | _ a b =>
    refine (Set.toFinite {a, b}).subset fun x hx => ?_
    simpa using hx

instance (X : NodalSurface m) : Finite (nodalPts X) := (finite_nodalPts X).to_subtype

variable (X : NodalSurface m) (u : X.S → Q)

/-- **The data of the semi-norms of memoir p. 66** along `u : S → Q`. -/
structure HolAtlas where
  /-- The index set of the discs. -/
  ι : Type
  [fin : Fintype ι]
  /-- The holomorphic disc coordinates. -/
  disc : ι → OpenPartialHomeomorph X.S ℂ
  disc_hol : ∀ i, P1soHolChart X (disc i)
  disc_target : ∀ i, Metric.closedBall 0 2 ⊆ (disc i).target
  disc_avoid : ∀ i, Disjoint (disc i).source (nodalPts X)
  /-- The chart of `Q` over the disc `i`. -/
  discQ : ι → OpenPartialHomeomorph Q E
  discQ_mem : ∀ i, discQ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q
  disc_image : ∀ i, ∀ y ∈ (disc i).source, u y ∈ (discQ i).source
  /-- The holomorphic coordinate at the nodal point `x`. -/
  neck : nodalPts X → OpenPartialHomeomorph X.S ℂ
  neck_hol : ∀ x, P1soHolChart X (neck x)
  neck_mem : ∀ x : nodalPts X, x.1 ∈ (neck x).source
  neck_zero : ∀ x : nodalPts X, neck x x.1 = 0
  neck_target : ∀ x, Metric.closedBall 0 1 ⊆ (neck x).target
  /-- The chart of `Q` over the coordinate disc of the nodal point `x`. -/
  neckQ : nodalPts X → OpenPartialHomeomorph Q E
  neckQ_mem : ∀ x, neckQ x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q
  neck_image : ∀ x, ∀ y ∈ (neck x).source, u y ∈ (neckQ x).source
  /-- The chart of `Q` is the same at the two points of a nodal pair. -/
  neckQ_pair : ∀ x y : nodalPts X, s(x.1, y.1) ∈ X.nodes → neckQ x = neckQ y
  cover : ∀ y : X.S, (∃ i, y ∈ (disc i).source ∧ ‖disc i y‖ ≤ 1) ∨
    ∃ x, y ∈ (neck x).source ∧ ‖neck x y‖ ≤ Real.exp (-2 * Real.pi)

attribute [instance] HolAtlas.fin

namespace HolAtlas

variable {X u} (A : HolAtlas (E := E) X u)

instance : Fintype (nodalPts X) := Fintype.ofFinite _

/-- The point of the disc `i` with strip coordinate `p`. -/
def discPt (i : A.ι) (p : ℝ × ℝ) : X.S := (A.disc i).symm (stripDisc p)

/-- The point with positive polar coordinate `p = (s, t)`, `s ≥ 0`, at the nodal point `x`. -/
def neckPt (x : nodalPts X) (p : ℝ × ℝ) : X.S := (A.neck x).symm (expPolar p)

/-- The local representative of `η` in the disc `i`, coordinate `k`, with the cut-off. -/
def discRep (i : A.ι) (k : Fin (finrank ℝ E)) (η : Section E X) : ℝ × ℝ → ℝ := fun p =>
  discCut p * crd k (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (A.discQ i) (u (A.discPt i p)) (η (A.discPt i p)))

/-- The asymptotic constant at the nodal point `x`, coordinate `k`. -/
def neckConst (x : nodalPts X) (k : Fin (finrank ℝ E)) (η : Section E X) : ℝ :=
  crd k (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (A.neckQ x) (u x.1) (η x.1))

/-- The neck representative `β(s) (v(s, t) - c)`. -/
def neckRep (x : nodalPts X) (k : Fin (finrank ℝ E)) (η : Section E X) : ℝ × ℝ → ℝ := fun p =>
  Real.smoothTransition p.1 *
    (crd k (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (A.neckQ x) (u (A.neckPt x p)) (η (A.neckPt x p))) -
      A.neckConst x k η)

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- The space of the tuples of local representatives:
`∏_{discs × coordinates} H^{3+m,δ_m} × ∏_{nodal points × coordinates} (ℝ ⊕ H^{3+m,δ_m})`. -/
def blocks : ScBanach :=
  haveI := Classical.decEq A.ι
  (finPiSc fun _ : A.ι × Fin (finrank ℝ E) => Neck.scCyl δ h0 hmono).prod
    (finPiSc fun _ : nodalPts X × Fin (finrank ℝ E) => Neck.scCylC δ h0 hmono)

variable {A δ h0 hmono}

/-- The disc block `(i, k)` of an element of level `0`. -/
def discBlock (v : (A.blocks δ h0 hmono) 0) (i : A.ι) (k : Fin (finrank ℝ E)) :
    H 3 (Neck.δ_nonneg δ h0 hmono 0) := v.1 (i, k)

/-- The neck block `(x, k)`: the constant and the remainder. -/
def neckBlock (v : (A.blocks δ h0 hmono) 0) (x : nodalPts X) (k : Fin (finrank ℝ E)) :
    ℝ × H 3 (Neck.δ_nonneg δ h0 hmono 0) := v.2 (x, k)

/-- `v` is the tuple of the local representatives of `η`. -/
def IsRep (η : Section E X) (v : (A.blocks δ h0 hmono) 0) : Prop :=
  (∀ i k, (H.val (discBlock v i k) : ℝ × ℝ → ℝ) =ᵐ[cyl] A.discRep i k η) ∧
    ∀ x k, (neckBlock v x k).1 = A.neckConst x k η ∧
      (H.val (neckBlock v x k).2 : ℝ × ℝ → ℝ) =ᵐ[cyl] A.neckRep x k η

end HolAtlas

end GWMemoir.General
