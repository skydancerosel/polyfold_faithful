import GWMemoir.G3C3
import GWMemoir.G2G2

/-!
# The perturbation given by a family of branches

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 16.5.4,
16.6.3, 16.6.4 and Theorem 16.6.6, and *Applications of Polyfold Theory I*, Memoirs AMS 248,
no. 1179, Theorem 1.12.

* `G3Fn.scale t β`: the function `t β`; `g3cLam_scale_rep`: near every point `Λ_{t β b}` is
  represented by the sections `t β s_l` with the weights `1/k`.
* `continuous_g3cCl`, **`G3Cut.eventually_one`**: `β = 1` near every point over `K`.
* **`exists_canonical_g3cT`**: over charts with `P1ChartGood`, if the class of `Λ_b` is controlled
  by `(n, U)` and the branches are transversal in charts, there is an oriented perturbed solution
  set of the class, admissible for `(n, U)`, with the canonical orientation.
* `G2gAux.exists_control`, **`G2gAux.exists_canonical`**: the statements for the section `∂̄_{J₀}`
  over the space of null-homotopic stable maps of genus `1` into a flat torus;
  `G2gAux.exists_control_zero`: the hypotheses of `G2gAux.exists_control` hold there.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.StrongBundle
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction
open Polyfold.StrongBundle.LocalIso Polyfold.EpStrongBundle Polyfold.SBLocalization
open Polyfold.StrongPolyfoldBundleStructure Polyfold.CylinderSobolev
open Neck

/-- The function `t β`. -/
abbrev G3Fn.scale {C : GroupoidalCategory.{1}} {κ : Type*} {Φ : κ → C.Uniformizer} (t : ℝ)
    (β : G3Fn Φ) : G3Fn Φ := (G3Fn.const t).mul β

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k₀ : ℕ} {δ : ℝ} {J : AlmostComplexStructure E Q}

variable {C : GroupoidalCategory.{1}} {κ : Type} [Countable κ] {Φ : κ → C.Uniformizer}
  [∀ i, Nonempty (Φ i).O] {Λ : Type*} [Group Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ]
  [T2Space Λ] {I : G1ycInv Φ Λ}
  {F : κ → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)] {D : ∀ i, GwIsoBunData (Φ i) (F i)} {T : G2cCocycle D}
  (hH : G2cData I T) {k : ℕ} (b : G3Br T k)
  {Lb : StableMapLabel om m k₀ δ C} {g : ∀ i q, (D i).rep.L q} (hs : G2cSec Lb J T g)
  (k' : ℕ) (δ' : ℝ) (hk : 0 < k)

local notation "MM" => g2fMX hH

include hk in
/-- **The local representation of `Λ_{t β b}`**: if over `V ⊆ O_i` the values of `b` are those of
the sc⁺-sections `s_l`, then `Λ_{t β b}` is represented over `V` by the sc⁺-sections `t β s_l` with
the weights `1/k`; the value of `t β s_l` at `q` is `t β(q) · value (π l)`. -/
theorem g3cLam_scale_rep (t : ℝ) (β : G3Fn Φ) (i : G2cIx Φ) {V : Set (Φ i.1).O} (hV : IsOpen V)
    {s : Fin k → (Φ i.1).O → (D i.1).K} (hsV : ∀ l, (D i.1).B.IsScPlusSectionOn (s l) V)
    (hπ : ∀ q ∈ V, ∃ π : Equiv.Perm (Fin k), ∀ l, s l q = (D i.1).lift q (b.val i.1 q (π l))) :
    (∀ l, (D i.1).B.IsScPlusSectionOn (g3cSmulSec (β.scale t) i.1 V s l) V) ∧
    (∀ q ∈ V, ∃ π : Equiv.Perm (Fin k), ∀ l, g3cSmulSec (β.scale t) i.1 V s l q =
      (D i.1).lift q ((t * β.toFun i.1 q) • b.val i.1 q (π l))) ∧
    IsLocalRepOn (MM) (g3cLam hH (b.smul (β.scale t))) (Sigma.mk (ULift.up i) '' V)
      (fun l => g3cBr hH i (g3cSmulSec (β.scale t) i.1 V s l)) fun _ => (1 / k : ℚ≥0) :=
  ⟨g3cSmulSec_scPlus _ _ hV hsV, b.smul_local (β.scale t) i.1 hsV hπ,
    isLocalRepOn_g3cLam hH (b.smul (β.scale t)) hk i hV (g3cSmulSec_scPlus _ _ hV hsV)
      (b.smul_local (β.scale t) i.1 hsV hπ)⟩

/-- `q ↦ [(i, q)] ∈ Z` is continuous. -/
theorem continuous_g3cCl (i : κ) : Continuous (g3cCl hH i) := by
  have key : ∀ (Ψ : C.Uniformizer) (i' : G2cIx Φ) (e : Φ i'.1 = Ψ),
      Continuous fun q : Ψ.O => g3cMk hH i' (g3cCast e q) := by
    rintro _ i' rfl
    exact continuous_sigmaMk (σ := fun i : ULift.{1} (G2cIx Φ) => (Φ i.down.1).O)
      (i := ULift.up i')
  have h1 : Continuous (g3cPt hH i) := key _ _ (g2cIx_exists (Φ := Φ) i).choose_spec
  have h2 := (g3cStr hH).continuous_γπ.comp h1
  exact h2.congr fun q => g3cPt_class hH i q

variable {hH} in
/-- **`β = 1` near every point over `K`.** -/
theorem G3Cut.eventually_one {K U : Set (g3cZ hH)} {β : G3Fn Φ} (h : G3Cut hH K U β) {i : κ}
    {q : (Φ i).O} (hq : g3cCl hH i q ∈ K) : ∀ᶠ q' in 𝓝 q, β.toFun i q' = 1 := by
  obtain ⟨N, h1, h2, -, h4⟩ := h.eq_one
  exact Filter.mem_of_superset ((h1.preimage (continuous_g3cCl hH i)).mem_nhds (h2 hq))
    fun q' hq' => h4 i q' hq'

variable (hgood : ∀ i, P1ChartGood (Φ i).P)
  (hcr : G2cCRProps (g2cBdlF hH) (g2c_339 hH) (g2cRepOf hH hs k' δ')
    (g2cRepOf_dbarInDom hH hs k' δ') (g2cBdlC hH))

variable {b}

include hgood in
/-- **The perturbed solution set of a family of branches** (Theorem 16.6.6): for a pair `(n, U)`
controlling compactness, a family `b` of branches with class controlled by `(n, U)` and transversal
in charts, and an orientation `o` with the standing input: the class of `Λ_b` has an oriented
perturbed solution set, admissible for `(n, U)`, with the canonical orientation. -/
theorem exists_canonical_g3cT {n : g3cY hH → ℝ} {U : Set (g3cZ hH)}
    (hcc : (g2cSecOf hH hs k' δ' hcr).1.ControlsCompactness n U)
    (hct : (g3cT hH b hk).IsControlledBy n U) (ht : G3cTransv b g) {m' : ℕ}
    {o : OrientationRep (g2cSecOf hH hs k' δ' hcr)} (H : CanonicalGermInput o (m' + 1)) :
    ∃ P : OrientedPerturbation (g2cSecOf hH hs k' δ' hcr).1 m', P.t = g3cT hH b hk ∧
      P.IsAdmissible n U ∧ IsCanonicalSolutionSet o P :=
  theorem_16_6_6_solutionSet_noBumps (g2eFam_boundary hH hgood) hcc.1 hcc.2.1 hcc H (g3cT hH b hk)
    hct (isInGeneralPositionWith_g3cT hH hs k' δ' hk (fun i q => (hgood i q).1) ht hcr)

end Fam

/-! ## The space of null-homotopic stable maps of genus `1` -/

namespace G2gAux

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] (L : TorusLattice E) {J₀ : E →L[ℝ] E}
  (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {δ : ℕ → ℝ} {hmono : StrictMono δ} (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  (X : G2gAux E hδ0.le hmono) (k' : ℕ) (δ' : ℝ)

/-- The cocycle of the bundle `W → Z`. -/
abbrev coc := g2dFamCoc L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 (hδ 0)
  isCutoff_stdCutoff X.hc0 X.hc1 X.hsl

/-- The values of `∂̄_{J₀}` over the charts. -/
abbrev val := g2dFamCR L (g2aCst J₀ hsq) hsq hskew X.S X.j X.hD X.F X.hS X.hF hδ0 hδ X.G X.hc0
  X.hc1 X.hsl

/-- The charts have degeneracy index `0` and Hilbert norms. -/
theorem good : ∀ i, P1ChartGood (g1yfCharts L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 (hδ 0)
    isCutoff_stdCutoff X.hc0 X.hc1 X.hsl i).P :=
  g2e_g1yfCharts_good L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 (hδ 0)
    isCutoff_stdCutoff X.hc0 X.hc1 X.hsl

variable {k : ℕ} (b : G3Br (X.coc L hsq hskew hδ0 hδ) k) (hk : 0 < k)

/-- **Control over `Z`**: for a pair `(n, U)` controlling compactness and `k > 0` branches `b` there
are a cut-off function `β`, equal to `1` near the constant maps and supported over `U`, and `t₀ > 0`
such that the class of `Λ_{t β b}` is controlled by `(n, U)` for `0 ≤ t ≤ t₀`. -/
theorem exists_control [Fact L.Cocompact] {n : g3cY (X.data L hsq hskew hδ0 hδ) → ℝ}
    {U : Set (g3cZ (X.data L hsq hskew hδ0 hδ))}
    (hcc : (X.dbar L hsq hskew hδ0 hδ k' δ').1.ControlsCompactness n U) :
    ∃ (β : G3Fn (g1yfCharts L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 (hδ 0) isCutoff_stdCutoff X.hc0
        X.hc1 X.hsl)) (t₀ : ℝ),
      G3Cut (X.data L hsq hskew hδ0 hδ) (X.dbar L hsq hskew hδ0 hδ k' δ').1.solutionSet U β ∧
      0 < t₀ ∧ ∀ t, 0 ≤ t → t ≤ t₀ →
        (g3cT (X.data L hsq hskew hδ0 hδ) (b.smul (β.scale t)) hk).IsControlledBy n U :=
  exists_isControlledBy_of_controlsCompactness (X.data L hsq hskew hδ0 hδ) b hk
    (g2fFam_bump L hsq hskew X.S X.j X.hD X.hS X.hF hδ0 hδ X.hc0 X.hc1 X.hsl)
    (g2gMain L hsq hskew hδ0 hδ X k' δ').compact hcc

/-- **The perturbed solution set over `Z`**: for the orientation `o` of `∂̄_{J₀}`, a pair `(n, U)`
controlling compactness, and a family `b` of branches with class controlled by `(n, U)` and
transversal in charts, the class of `Λ_b` has an oriented perturbed solution set of dimension `2`,
admissible for `(n, U)`, with the canonical orientation. -/
theorem exists_canonical [Fact L.Cocompact] {n : g3cY (X.data L hsq hskew hδ0 hδ) → ℝ}
    {U : Set (g3cZ (X.data L hsq hskew hδ0 hδ))}
    (hcc : (X.dbar L hsq hskew hδ0 hδ k' δ').1.ControlsCompactness n U)
    (hct : (g3cT (X.data L hsq hskew hδ0 hδ) b hk).IsControlledBy n U)
    (ht : G3cTransv b (X.val L hsq hskew hδ0 hδ))
    (o : OrientationRep (X.dbar L hsq hskew hδ0 hδ k' δ'))
    (ho : o.a = X.rep L hsq hskew hδ0 hδ k' δ') :
    ∃ P : OrientedPerturbation (X.dbar L hsq hskew hδ0 hδ k' δ').1 1,
      P.t = g3cT (X.data L hsq hskew hδ0 hδ) b hk ∧ P.IsAdmissible n U ∧
        IsCanonicalSolutionSet o P :=
  exists_canonical_g3cT (X.data L hsq hskew hδ0 hδ) (X.sec L hsq hskew hδ0 hδ) k' δ' hk
    (X.good L hsq hskew hδ0 hδ) (X.crProps L hsq hskew hδ0 hδ k' δ') hcc hct ht
    ⟨by rw [ho]; exact (g2gMain L hsq hskew hδ0 hδ X k' δ').fredholm,
      (g2gMain L hsq hskew hδ0 hδ X k' δ').index o ho⟩

/-- The hypotheses of `exists_control` hold: a pair controlling compactness exists, and so do
families of `k` branches (for instance with values `0`). -/
theorem exists_control_zero [Fact L.Cocompact] (k : ℕ) :
    Nonempty (G3Br (X.coc L hsq hskew hδ0 hδ) k) ∧
    ∃ (n : g3cY (X.data L hsq hskew hδ0 hδ) → ℝ) (U : Set (g3cZ (X.data L hsq hskew hδ0 hδ))),
      (X.dbar L hsq hskew hδ0 hδ k' δ').1.ControlsCompactness n U := by
  obtain ⟨n, U, h, -⟩ := (g2gMain L hsq hskew hδ0 hδ X k' δ').invariant
    (g2fOr L hsq hskew hδ0 hδ X k' δ') (g2fOr_a L hsq hskew hδ0 hδ X k' δ')
  exact ⟨⟨G3Br.zero _ k⟩, n, U, h⟩

end G2gAux

end GWMemoir
