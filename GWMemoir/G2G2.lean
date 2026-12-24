import GWMemoir.G2B11
import GWMemoir.G2F10
import GWMemoir.G2F13
import GWMemoir.G2G1

/-!
# The natural orientation of `∂̄_{J₀}` in genus `1`, and Theorem 1.12

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.11, 1.12 and 4.6
(p. 101: the section `∂̄_J` has a natural orientation), for `g = 1`, `m = 1`, `A = 0` and the target
`E / Λ` with a constant compatible `J₀`; 2021 book, Definitions 12.5.4 and 16.6.5.

* `g2fXRead`: the reading over a chart of an orientation of `∂̄_{J₀}` on the model functor.
* **`G2fComplex`**: the orientation is the complex orientation of `det(D) = λ(ker D) ⊗ λ*(coker D)`
  at the constant maps with smooth domain (`G2fComplexAt`), over every chart.
* **`g2f_existsUnique`**: for all auxiliary data there is exactly one orientation of `∂̄_{J₀}`
  (Definition 16.6.5) on the model functor with this property; `g2fOr`: this orientation;
  `g2fOr_nat`: at every point it is read as the natural orientation of `(τ, w) ↦ D_τ w`.
* **`g2fMain`**: the index is `2` and Theorem 1.12 holds for it.
* **`g2f_main`**, `g2f_main_std`: the statements for all lattices, `J₀` and weights; the case
  `ℝ² / ℤ²`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev Polyfold.PolyfoldClass
  Polyfold.StrongPolyfoldBundle Polyfold.GroupoidalCategory.BasicConstruction
  Polyfold.SBLocalization
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir

open Neck

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] (L : TorusLattice E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {δ : ℕ → ℝ} {hmono : StrictMono δ} (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  (X : G2gAux E hδ0.le hmono) (k' : ℕ) (δ' : ℝ)

local notation "CH" => g1yfCharts L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 (hδ 0) isCutoff_stdCutoff
  X.hc0 X.hc1 X.hsl
local notation "CF" => g2dFam L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 (hδ 0)
  isCutoff_stdCutoff X.hc0 X.hc1 X.hsl
local notation "GF" => g2dFamCR L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G
  X.hc0 X.hc1 X.hsl
local notation "TA" => g2fFam_tame L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 hδ X.hc0 X.hc1 X.hsl
local notation "BU" => g2fFam_bump L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 hδ X.hc0 X.hc1 X.hsl
local notation "FR" => g2fFam_fred L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G
  X.hc0 X.hc1 X.hsl fun _ => rfl
local notation "SM" => g2fSm0 L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 hδ X.hc0 X.hc1 X.hsl
local notation "NAT" => g2fFamNat L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G
  X.hc0 X.hc1 X.hsl fun _ => rfl
local notation "OF" => g2fFamOr L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G
  X.hc0 X.hc1 X.hsl fun _ => rfl
local notation "HH" => G2gAux.data L hsq hskew hδ0 hδ X
local notation "SS" => G2gAux.sec L hsq hskew hδ0 hδ X
local notation "CR" => G2gAux.crProps L hsq hskew hδ0 hδ X k' δ'
local notation "DB" => G2gAux.dbar L hsq hskew hδ0 hδ X k' δ'
local notation "RP" => G2gAux.rep L hsq hskew hδ0 hδ X k' δ'

/-! ## 1. The property at the constant maps -/

/-- **The reading over the chart `i`** of an orientation of `∂̄_{J₀}` on the model functor: an
orientation of the section over the chart. -/
def g2fXRead (o : OrientationRep (DB)) (h : o.a = (RP)) (i : G2cIx (CH)) :
    ∀ q (hs : q ∈ ((CH) i.1).P.smoothSet),
      Orx (g2fS (D := fun i => ((CF) i).data) (GF) i.1) ((FR) i.1).toIsScFredholmSection q hs :=
  g2fRead (HH) (SS) k' δ' (FR) (BU) (CR) o h i

/-- **The orientation is the complex one at the constant maps.**  `o` is given on the model functor
of the charts, and over every chart, at every point `q` which is a constant map with smooth domain,
it is the complex orientation of `det(D) = λ(ker D) ⊗ λ*(coker D)` for the linearization
`D(δτ, δw) = D_τ δw` with `ker D = ℂ ⊕ E`, `coker D = E` (`G2fComplexAt`). -/
def G2fComplex (o : OrientationRep (DB)) : Prop :=
  ∃ h : o.a = (RP), ∀ (i : G2cIx (CH)), ∀ q ∈ (SM) i.1,
    (∃ x, (((CH) i.1).obj q).1.u = fun _ => x) →
      G2fComplexAt L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 isCutoff_stdCutoff
        X.hc0 X.hc1 (C := (CF) i.1) ((BU) i.1) ((FR) i.1)
        (g2fXRead L hsq hskew hδ0 hδ X k' δ' o h i) q

/-- Over a chart, at a constant map: natural is the same as complex. -/
theorem g2fX_iff (i : Option X.ι) {o : ∀ q (hs : q ∈ ((CH) i).P.smoothSet),
      Orx (g2fS (D := fun i => ((CF) i).data) (GF) i) ((FR) i).toIsScFredholmSection q hs}
    {q : ((CH) i).O} (h : ∃ x, (((CH) i).obj q).1.u = fun _ => x) :
    (NAT) i o q ↔ G2fComplexAt L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0
      isCutoff_stdCutoff X.hc0 X.hc1 (C := (CF) i) ((BU) i) ((FR) i) o q :=
  g2fNat_iff_complex L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 isCutoff_stdCutoff
    X.hc0 X.hc1 ((BU) i) ((FR) i)
    (g2dFamCR_CR L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G X.hc0 X.hc1
      X.hsl (fun _ => rfl) i)
    ((g2bFam_eq_zero_iff_const L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G
      X.hc0 X.hc1 X.hsl (fun _ => rfl) i q).2 h)

/-! ## 2. Existence and uniqueness -/

/-- **The natural orientation of `∂̄_{J₀}`** (Definition 16.6.5), assembled from the natural
orientations over the charts. -/
def g2fOr : OrientationRep (DB) :=
  g2fOrRep (HH) (SS) k' δ' (FR) (TA) (BU) (CR) (OF)
    (g2fFamOr_or L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G X.hc0 X.hc1 X.hsl
      fun _ => rfl)
    (g2fFam_grp L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G X.hc0 X.hc1 X.hsl
      fun _ => rfl)
    (g2fFam_agr L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G X.hc0 X.hc1 X.hsl
      fun _ => rfl)

/-- It is given on the model functor of the charts. -/
theorem g2fOr_a : (g2fOr L hsq hskew hδ0 hδ X k' δ').a = (RP) := rfl

/-- Its readings are the natural orientations over the charts. -/
theorem g2fOr_read (h : (g2fOr L hsq hskew hδ0 hδ X k' δ').a = (RP)) (i : G2cIx (CH)) :
    g2fXRead L hsq hskew hδ0 hδ X k' δ' (g2fOr L hsq hskew hδ0 hδ X k' δ') h i = (OF) i.1 :=
  g2fRead_orRep (HH) (SS) k' δ' (FR) (TA) (BU) (CR) _ _ _ h i

/-- **At every point of the charts it is read as the natural orientation of `(τ, w) ↦ D_τ w`.** -/
theorem g2fOr_nat (h : (g2fOr L hsq hskew hδ0 hδ X k' δ').a = (RP)) (i : G2cIx (CH))
    (q : ((CH) i.1).O) :
    (NAT) i.1 (g2fXRead L hsq hskew hδ0 hδ X k' δ' (g2fOr L hsq hskew hδ0 hδ X k' δ') h i) q := by
  rw [g2fOr_read]
  exact g2fFamOr_nat L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G X.hc0 X.hc1
    X.hsl (fun _ => rfl) i.1 q

/-- **It is the complex orientation at the constant maps.** -/
theorem g2fOr_complex :
    G2fComplex L hsq hskew hδ0 hδ X k' δ' (g2fOr L hsq hskew hδ0 hδ X k' δ') :=
  ⟨rfl, fun i q _ hx => (g2fX_iff L hsq hskew hδ0 hδ X i.1 hx).1
    (g2fOr_nat L hsq hskew hδ0 hδ X k' δ' rfl i q)⟩

/-- **An orientation which is the complex one at the constant maps is the natural one.** -/
theorem G2fComplex.eq {o : OrientationRep (DB)} (h : G2fComplex L hsq hskew hδ0 hδ X k' δ' o) :
    o = g2fOr L hsq hskew hδ0 hδ X k' δ' := by
  obtain ⟨h0, h⟩ := h
  refine g2fRead_ext (HH) (SS) k' δ' (FR) (TA) (BU) (CR) o _ h0 rfl fun i => ?_
  refine Eq.trans ?_ (g2fOr_read L hsq hskew hδ0 hδ X k' δ' rfl i).symm
  exact g2fFam_eq_of_const L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G X.hc0
    X.hc1 X.hsl (fun _ => rfl) i.1
    (g2fRead_isSectionOr (HH) (SS) k' δ' (FR) (TA) (BU) (CR) o h0 i)
    fun q hq hx => (g2fX_iff L hsq hskew hδ0 hδ X i.1 hx).2 (h i q hq hx)

/-- **For all auxiliary data there is exactly one orientation of `∂̄_{J₀}` on the model functor
which is the complex one at the constant maps.** -/
theorem g2f_existsUnique :
    ∃! o : OrientationRep (DB), G2fComplex L hsq hskew hδ0 hδ X k' δ' o :=
  ⟨_, g2fOr_complex L hsq hskew hδ0 hδ X k' δ', fun _ h => h.eq L hsq hskew hδ0 hδ X k' δ'⟩

/-! ## 3. Theorem 1.12 with the natural orientation -/

variable [Fact L.Cocompact]

/-- **The conclusions for the natural orientation**, for the auxiliary data `X`. -/
structure G2fMain : Prop where
  /-- Theorems 1.10, 1.11, 4.6 and 1.12 for the orientations on the model functor. -/
  main : G2gMain L hsq hskew hδ0 hδ X k' δ'
  /-- There is exactly one orientation which is the complex one at the constant maps. -/
  existsUnique : ∃! o : OrientationRep (DB), G2fComplex L hsq hskew hδ0 hδ X k' δ' o
  /-- Theorem 4.6: `∂̄_{J₀}` with this orientation has index `2`. -/
  index : G2cIndex (g2fOr L hsq hskew hδ0 hδ X k' δ') 2
  /-- Theorem 1.12 for this orientation: the integral of `ev^* τ`, `τ` a closed sc-differential
  form of degree `2` on `E/Λ`, over the solution set of an admissible perturbation. -/
  invariant : G2eInvariant (X.data L hsq hskew hδ0 hδ) (X.sec L hsq hskew hδ0 hδ) k' δ'
    (X.crProps L hsq hskew hδ0 hδ k' δ') 1 (g2fOr L hsq hskew hδ0 hδ X k' δ')
    (X.ev L hsq hskew hδ0 hδ)

/-- **The conclusions hold for all auxiliary data.** -/
theorem g2fMain : G2fMain L hsq hskew hδ0 hδ X k' δ' where
  main := g2gMain L hsq hskew hδ0 hδ X k' δ'
  existsUnique := g2f_existsUnique L hsq hskew hδ0 hδ X k' δ'
  index := (g2gMain L hsq hskew hδ0 hδ X k' δ').index _ rfl
  invariant := (g2gMain L hsq hskew hδ0 hδ X k' δ').invariant _ rfl

end Main

/-- **Memoir Theorems 1.10, 1.11, 1.12 and 4.6 for the null-homotopic stable maps of genus `1` with
one marked point into `E/Λ`**, `E ≠ 0`, `Λ` cocompact, with a constant complex structure `J₀`
compatible with the flat `ω₀`, and all weights `0 < δ₀ < δ₁ < … < 2π`: the auxiliary data exist, and
for every choice of them the section `∂̄_{J₀}` has exactly one orientation which is the complex one
at the constant maps, its index is `2`, and Theorem 1.12 holds for it. -/
theorem g2f_main {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (L : TorusLattice E) (hL : L.Cocompact)
    {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
    (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
    {δ : ℕ → ℝ} (hδ0 : 0 < δ 0) (hmono : StrictMono δ) (hδ : ∀ m, δ m < 2 * Real.pi) :
    haveI : Fact L.Cocompact := ⟨hL⟩
    IsCompatible (torusOmega L J₀ hsq hskew) (torusJ L J₀ hsq) ∧
      Nonempty (G2gAux E hδ0.le hmono) ∧
      ∀ (X : G2gAux E hδ0.le hmono) (k' : ℕ) (δ' : ℝ), G2fMain L hsq hskew hδ0 hδ X k' δ' :=
  haveI : Fact L.Cocompact := ⟨hL⟩
  ⟨torus_isCompatible L hsq hskew, g2gAux_nonempty E hδ0.le hmono,
    fun X k' δ' => g2fMain L hsq hskew hδ0 hδ X k' δ'⟩

/-- **The case `ℝ² / ℤ²`** with `J₀(x, y) = (-y, x)` and the weights `nodeWeights`. -/
theorem g2f_main_std :
    haveI : Fact (stdLattice 1).Cocompact := ⟨stdLattice_cocompact 1⟩
    IsCompatible (torusOmega (stdLattice 1) (stdJ 1) (stdJ_sq 1) (stdJ_skew 1))
        (torusJ (stdLattice 1) (stdJ 1) (stdJ_sq 1)) ∧
      Nonempty (G2gAux (StdE 1) nodeWeights_spec.1.le nodeWeights_spec.2.1) ∧
      ∀ (X : G2gAux (StdE 1) nodeWeights_spec.1.le nodeWeights_spec.2.1) (k' : ℕ) (δ' : ℝ),
        G2fMain (stdLattice 1) (stdJ_sq 1) (stdJ_skew 1) nodeWeights_spec.1 nodeWeights_spec.2.2
          X k' δ' :=
  g2f_main (stdLattice 1) (stdLattice_cocompact 1) (stdJ_sq 1) (stdJ_skew 1) nodeWeights_spec.1
    nodeWeights_spec.2.1 nodeWeights_spec.2.2

end GWMemoir
