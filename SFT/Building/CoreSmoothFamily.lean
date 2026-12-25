import SFT.Building.PreUniformizer
import GWMemoir.General.CoreSmoothGermsClosed
import GWMemoir.Reductions

/-!
# Core-smooth families of transitions between charts at buildings

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 10 and 17; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 and
Lemmas 3.14–3.17; blueprint for the stable buildings, 12.1, 12.5.

* **`ChartData.SmoothFamilyAt`**: core-smooth families of isomorphisms between the glued surfaces of two charts: on every piece a smooth family in the sense of `SmoothIsoAt`, with the normal form at the
  nodal pairs and interfaces with gluing parameter `0`.
* **`ChartData.IsSmoothGerm`**: the regularity of a family of transitions `p ↦ (p, Φ(p), f(p))`: `f` is sc-smooth, and `Φ` is a core-smooth family in finitely many sc-smooth parameters `θ(p)`.
* **`ChartData.HasTransition`**: the statement of 12.1 for one isomorphism `Φ₀ : Ψ(p₀) → Ψ'(p₀')`.

This file contains the definitions; the operations are in `CoreSmoothOperations`, `CoreSmoothClosed` and `CoreSmoothUnique`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface
open GroupoidStr (TransitionSet)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

namespace ChartData

variable {X X' X'' : ChartData δ}

/-! ## 1. Families of isomorphisms -/

/-- The gluing parameters `ã(p)` of the piece `c`, at the interfaces included. -/
def gpar (p : X.Sp 0) (c : X.I) : GluingPar (X.Y c) := (X.𝓕.T.F c).a (X.𝓕.parO p c)

/-- The discs of the piece `c`. -/
abbrev disks (X : ChartData δ) (c : X.I) : SmallDiskStructure (X.Y c) := (X.𝓕.S.G c).𝒟

/-- **A core-smooth family of isomorphisms** `φ_t : S_{ã(p(t))} → S'_{ã'(p'(t))}` near `t₀`, in the parameters `θ(t)`. The family is given by the relation `R t y y'`, `φ_t([y]) = [y']`, on `S` and
`S'`. There is a bijection `e` of the pieces, and on every piece `φ_t` is a smooth family of isomorphisms in the sense of `SmoothIsoAt`: it has smooth lifts near the points which are not nodal, and
the normal form of 4.4 at the nodal pairs with parameter `0`, the interfaces included. -/
def SmoothFamilyAt {T : Type*} [TopologicalSpace T] {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (θ : T → W) (p : T → X.Sp 0) (p' : T → X'.Sp 0)
    (R : T → (NodedSurface.sigma X.Y).S → (NodedSurface.sigma X'.Y).S → Prop) (t₀ : T) : Prop :=
  ∃ e : X.I ≃ X'.I, ∀ c, ∃ (φ : ∀ t, (X.disks c).Glued (gpar (p t) c).toPlumbing → (X'.disks (e c)).Glued (gpar (p' t) (e c)).toPlumbing)
    (ψ : ∀ t, (X'.disks (e c)).Glued (gpar (p' t) (e c)).toPlumbing → (X.disks c).Glued (gpar (p t) c).toPlumbing),
    SmoothIsoAt (X.disks c) (X'.disks (e c)) θ (fun t => gpar (p t) c) (fun t => gpar (p' t) (e c)) φ ψ t₀ ∧
      ∀ᶠ t in 𝓝 t₀, (∀ ζ, ψ t (φ t ζ) = ζ) ∧ ∀ y ∈ (X.disks c).dom (gpar (p t) c).toPlumbing, ∀ y' ∈ (X'.disks (e c)).dom (gpar (p' t) (e c)).toPlumbing,
        φ t ((X.disks c).proj _ y) = (X'.disks (e c)).proj _ y' → R t ⟨c, y⟩ ⟨e c, y'⟩

/-! ## 2. Germs of transitions -/

variable (hX : X.IsFull) (hX' : X'.IsFull) (hX'' : X''.IsFull)

/-- The point `p` of the source of a transition `(p, Φ, p')`. -/
abbrev trSrc {hX : X.IsFull} {hX' : X'.IsFull} (b : (X.uniformizer hX).Trans (X'.uniformizer hX')) : X.Space := b.src

/-- The point `p'` of the target. -/
abbrev trTgt {hX : X.IsFull} {hX' : X'.IsFull} (b : (X.uniformizer hX).Trans (X'.uniformizer hX')) : X'.Space := b.tgt

/-- The isomorphism of a morphism with given source and target. -/
def morIso {φ : (buildings δ).Mor} {a b : (buildings δ).Obj} (hs : (buildings δ).toGroupoidStr.src φ = a) (ht : (buildings δ).toGroupoidStr.tgt φ = b) : Building.Iso a.1 b.1 := by
  subst hs; subst ht; exact φ.1.2.2

/-- The isomorphism `Φ : Ψ(p) → Ψ'(p')` of a transition. -/
def trIso {hX : X.IsFull} {hX' : X'.IsFull} (b : (X.uniformizer hX).Trans (X'.uniformizer hX')) :
    Building.Iso (glued (trSrc b).down.1 (trSrc b).down.2) (glued (trTgt b).down.1 (trTgt b).down.2) := morIso b.src_mor b.tgt_mor

/-- `Φ([y]) = [y']`. -/
def trRel {hX : X.IsFull} {hX' : X'.IsFull} (b : (X.uniformizer hX).Trans (X'.uniformizer hX')) (y : (NodedSurface.sigma X.Y).S) (y' : (NodedSurface.sigma X'.Y).S) : Prop :=
  (trIso b).φ.φ (pr (trSrc b).down.1 y) = pr (trTgt b).down.1 y'

/-- **The regularity of a family of transitions** `p ↦ Φ(p)` on a set `S` of parameters: near every point of `S` the target `p' = f(p)` is an sc-smooth function of `p`, and the isomorphisms are a
core-smooth family in finitely many parameters `θ(p)`, where `θ` is sc-smooth. The functions `f` and `θ` are defined on a relatively open set of the points with `r_m ≥ 0`. -/
def IsSmoothGerm (Φ : X.Space → (X.uniformizer hX).Trans (X'.uniformizer hX')) (S : Set X.Space) : Prop :=
  ∀ x₀ ∈ S, ∃ N : Set (X.Sp 0), IsOpen N ∧ x₀.down.1 ∈ N ∧
    (∃ f : X.Sp 0 → X'.Sp 0, IsScSmooth (N ∩ {p | ∀ m, 0 ≤ p.1.1 m}) f ∧ ∀ x ∈ S, x.down.1 ∈ N → (trTgt (Φ x)).down.1 = f x.down.1) ∧
    ∃ (P : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P) (_ : FiniteDimensional ℝ P) (θ : X.Sp 0 → P),
      IsScSmooth (F := ScBanach.const P) (N ∩ {p | ∀ m, 0 ≤ p.1.1 m}) θ ∧ ∀ x ∈ S, x.down.1 ∈ N →
        SmoothFamilyAt (fun x : X.Space => θ x.down.1) (fun x => (trSrc (Φ x)).down.1) (fun x => (trTgt (Φ x)).down.1) (fun x => trRel (Φ x)) x

/-- **The germ of transitions through an isomorphism `Φ₀ : Ψ(p₀) → Ψ'(p₀')`** (12.1): on a neighbourhood `N` of `p₀` there are an sc-smooth map `f` with `f(p₀) = p₀'`, which maps `O ∩ N` to `O'`,
and isomorphisms `Φ_p : Ψ(p) → Ψ'(f(p))` with `Φ_{p₀} = Φ₀`, which are a core-smooth family in finitely many sc-smooth parameters `θ(p)`. -/
def HasTransition {p₀ : X.Sp 0} {p₀' : X'.Sp 0} (hp : p₀ ∈ X.O) (hp' : p₀' ∈ X'.O) (Φ₀ : Building.Iso (glued p₀ hp) (glued p₀' hp')) : Prop :=
  ∃ (N : Set (X.Sp 0)) (f : X.Sp 0 → X'.Sp 0) (P : Type) (_ : NormedAddCommGroup P) (_ : NormedSpace ℝ P) (_ : FiniteDimensional ℝ P) (θ : X.Sp 0 → P),
    IsOpen N ∧ p₀ ∈ N ∧ IsScSmooth (N ∩ {p | ∀ m, 0 ≤ p.1.1 m}) f ∧ IsScSmooth (F := ScBanach.const P) (N ∩ {p | ∀ m, 0 ≤ p.1.1 m}) θ ∧ f p₀ = p₀' ∧
    ∃ (hf : ∀ p ∈ X.O ∩ N, f p ∈ X'.O) (Φ : ∀ p : ↥(X.O ∩ N), Building.Iso (glued p.1 p.2.1) (glued (f p.1) (hf p.1 p.2))),
      (∀ p : ↥(X.O ∩ N), p.1 = p₀ → ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p₀.1), ∀ y' ∈ MultiDisks.dom X'.𝓕.𝔅.𝒟 (gluePar p₀'.1),
        Φ₀.φ.φ (pr p₀ y) = pr p₀' y' → (Φ p).φ.φ (pr p.1 y) = pr (f p.1) y') ∧
      ∀ p : ↥(X.O ∩ N), SmoothFamilyAt (fun p : ↥(X.O ∩ N) => θ p.1) (fun p => p.1) (fun p => f p.1) (fun p y y' => (Φ p).φ.φ (pr p.1 y) = pr (f p.1) y') p

end ChartData

end SFT
