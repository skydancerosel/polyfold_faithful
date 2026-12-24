import GWMemoir.General.BubbleTreeState

/-!
# Convergence of stable maps to a noded stable map

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, Proposition 4.9 and Remark 4.10 (pp. 103–104).  Let `α_n = (S_n, j_n, M_n, D_n, u_n)` be a
sequence of stable maps and `α = (S, j, M, D, u)` a stable map.  The sequence converges geometrically
to `α` if the noded surfaces of the `α_n` are isomorphic to glued surfaces `S_{c_n}` with structures `k_n`,
where the gluing parameters `c_n` tend to `0` and the structures `k_n`, equal to `j` on the discs of a small
disk structure, tend to `j`; if the maps `u_n`, read on `S`, converge to `u` with all their derivatives,
locally uniformly off the nodal points; and if no energy is lost in the necks.

Compactness in this form is the content of Gromov's theorem for the sequences of `J`-holomorphic stable
maps of a fixed type and class.

* **`GeometricConvergence J αs α`**: the data of the convergence.
* `GeometricConvergence.gluedSeq`, `GeometricConvergence.pull`: the presentation of the surfaces and the
  maps read on `S`.
* `GeometricConvergence.comp`: subsequences.
* **`GeometricConvergence.ofBubbleState`**: a state of a bubble tree without points of concentration
  gives a geometric limit.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold Topology ContDiff ENNReal
open Set Filter MeasureTheory Metric Function

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q} {m k : ℕ} {δ : ℝ}

/-- **Geometric convergence** of the stable maps `α_n = (S_n, j_n, M_n, D_n, u_n)` to the stable map
`α = (S, j, M, D, u)`. -/
structure GeometricConvergence (J : AlmostComplexStructure E Q) (αs : ℕ → StableMap om m k δ)
    (α : StableMap om m k δ) where
  /-- a small disk structure of `(S, j, M, D)` -/
  𝒟 : SmallDiskStructure α.dom
  /-- the gluing parameters `c_n → 0`; some of them may vanish -/
  c : ℕ → PlumbingPar α.dom
  /-- the structures `k_n → j`, equal to `j` on the discs -/
  k : ℕ → AlmostComplexStructure E2 α.dom.S
  agrees : ∀ n, 𝒟.AgreesOn (k n)
  /-- isomorphisms of the noded surfaces `S_{c_n}`, with the structures `k_n`, onto the `S_n` -/
  iso : ∀ n, (𝒟.glueC (c n) (k n) (agrees n)).Iso (αs n).dom
  c_lim : ∀ x, Tendsto (fun n => (c n).at' x) atTop (𝓝 0)
  k_lim : Tendsto k atTop (𝓝 α.dom.j)
  /-- the maps converge in `C^∞`, locally uniformly off the nodal points -/
  conv : ∀ p, p ∉ nodalPts α.dom → SmoothConvAt E2 E atTop
    (fun n p => (αs n).u ((iso n).φ (𝒟.proj (c n) p))) α.u p
  /-- no energy is lost in the necks `|c_x| / ρ < |z| < ρ`: the energy tends to `0` for `n → ∞` and
  `ρ → 0` -/
  neck : ∀ x : nodalPts α.dom, LimMass (fun ρ n => energy om J
    (fun z => (αs n).u ((iso n).φ (𝒟.proj (c n) ((𝒟.chart x).symm z))))
      (annulus (‖parAt x.1 (c n)‖ / ρ) ρ)) 0

namespace GeometricConvergence

variable {αs : ℕ → StableMap om m k δ} {α : StableMap om m k δ} (C : GeometricConvergence J αs α)

/-- The presentation of the surfaces `S_n` by glued surfaces. -/
def gluedSeq : GluedSeq fun n => (αs n).dom where
  X := α.dom
  𝒟 := C.𝒟
  c := C.c
  k := C.k
  agrees := C.agrees
  iso := C.iso
  c_lim := C.c_lim
  k_lim := C.k_lim

/-- The point of `S_n` given by a point of `S`. -/
def pt (n : ℕ) (p : α.dom.S) : (αs n).dom.S := (C.iso n).φ (C.𝒟.proj (C.c n) p)

/-- The maps `u_n` read on `S`. -/
def pull (n : ℕ) (p : α.dom.S) : Q := (αs n).u (C.pt n p)

lemma pull_eq : C.gluedSeq.pull (fun n => (αs n).u) = C.pull := rfl

lemma smoothConvAt {p : α.dom.S} (hp : p ∉ nodalPts α.dom) : SmoothConvAt E2 E atTop C.pull α.u p :=
  C.conv p hp

lemma limMass (x : nodalPts α.dom) : LimMass
    (C.gluedSeq.neckEnergy om J (fun n => (αs n).u) x.1 (C.𝒟.chart x)) 0 := C.neck x

/-- Subsequences converge to the same limit. -/
def comp {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : GeometricConvergence J (fun n => αs (φ n)) α where
  𝒟 := C.𝒟
  c n := C.c (φ n)
  k n := C.k (φ n)
  agrees n := C.agrees (φ n)
  iso n := C.iso (φ n)
  c_lim x := (C.c_lim x).comp hφ
  k_lim := C.k_lim.comp hφ
  conv p hp := (C.conv p hp).comp_index hφ
  neck x := (C.neck x).comp hφ

/-- The sequence may be replaced by isomorphic stable maps. -/
def congrIso {βs : ℕ → StableMap om m k δ} (Φ : ∀ n, StableMap.Iso (αs n) (βs n)) :
    GeometricConvergence J βs α where
  𝒟 := C.𝒟
  c := C.c
  k := C.k
  agrees := C.agrees
  iso n := (C.iso n).trans (Φ n).φ
  c_lim := C.c_lim
  k_lim := C.k_lim
  conv p hp := (C.conv p hp).congr (.of_forall fun q => (Φ q.1).comm _) .rfl
  neck x := by
    have e : ∀ n z, (βs n).u (((C.iso n).trans (Φ n).φ).φ (C.𝒟.proj (C.c n) ((C.𝒟.chart x).symm z))) =
        (αs n).u ((C.iso n).φ (C.𝒟.proj (C.c n) ((C.𝒟.chart x).symm z))) := fun n z => (Φ n).comm _
    simp only [e]
    exact C.neck x

/-- **A state of a bubble tree without points of concentration is a geometric limit**, if the limit map
`V` on the noded surface satisfies the conditions of a stable map. -/
def ofBubbleState {ε : ℝ} (D : GluedSeq fun n => (αs n).dom) {V : D.X.S → Q}
    {Ψ : D.X.S → OpenPartialHomeomorph D.X.S ℂ} {M : D.X.S → ℝ≥0∞}
    (h : BubbleState om J ε (fun n => (αs n).u) D V ∅ Ψ M) (h1 : Continuous V)
    (h2 : ∀ p ∈ D.X.nodes, ∀ x ∈ p, D.X.IsClassNear (E := E) k δ V x)
    (h3 : ∀ x, (∀ p ∈ D.X.nodes, x ∉ p) → D.X.IsHlocNear (E := E) k V x)
    (h4 : ∀ x y, s(x, y) ∈ D.X.nodes → V x = V y) (h5 : ∀ x, 0 ≤ D.X.area om V x)
    (h6 : ∀ x, D.X.IsUnstableComponent x → 0 < D.X.area om V x) :
    GeometricConvergence J αs (⟨D.X, V, h1, h2, h3, h4, h5, h6⟩ : StableMap om m k δ) where
  𝒟 := D.𝒟
  c := D.c
  k := D.k
  agrees := D.agrees
  iso := D.iso
  c_lim := D.c_lim
  k_lim := D.k_lim
  conv p hp := h.conv p (Finset.notMem_empty p) hp
  neck x := h.neck x (Finset.notMem_empty x.1)

end GeometricConvergence

end GWMemoir.General
