import GWMemoir.P1Tau

/-!
# Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])` from named inputs

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Q = ℙ¹ = S²` (`S2`, the round sphere with its stereographic atlas), `ω = omS2`
(`GWMemoir.NodeQSphere`), `J = jStd` (`GWMemoir.Witnesses`), genus `0`, three marked points and
the class `A = [ℙ¹]`.  The evaluation is `ev = (ev₁, ev₂, ev₃) : Z → (S²)³` (`gwEv`, into the
polyfold `powClass E2 S2 3`), and the form is `τ = pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃` of
`GWMemoir.P1Tau` (`p1Tau D`).  Since `M̄_{0,3}` is a point, the factor `γ^*(PD τ)` of p. 9 is `1`,
and the invariant is `Ψ^{ℙ¹}_{[ℙ¹],0,3}(α₁, α₂, α₃) = ⟨pt, pt, pt⟩ = 1`.

## What is formalized

* `P1Value`: the value statement at `τ = p1Tau D` with value `v`: for some control pair
  `(n, U')`, every admissible perturbation inherited from the orientation `o` gives
  `∫_{S(∂̄_J, P)} ev^*τ = v`.
* `P1Sheet`: the sheet formula at `τ = p1Tau D` with value `v`: for every control pair, some
  admissible perturbation inherited from `o` integrates `ev^*τ` to `v`.
* `p1Value_of_sheet`: from bump functions, `∂Z = ∅`, Gromov compactness, the orientation with
  index `6` and the sheet formula, the value statement (`memoir_theorem_1_12`, Theorem 16.6.6 of
  the 2021 book).
* **`memoir_theorem_1_12_p1_of_inputs`**: for `ev = gwEv hev c` and the sheet formula with value
  `ε · ∫ τ`, `ε = ±1` (`∫ τ = P1DiscData.mass D = 1`, `P1DiscData.mass_eq_one`): bump functions,
  `∂Z = ∅`, and the value `ε · 1 ≠ 0` for every admissible perturbation inherited from `o`.

## The inputs

The statement is generic over the groupoidal category `C` of stable maps and its uniformizer
construction, as `memoir_theorem_1_12` in `GWMemoir.Invariants`: the transition data
(`Theorem_3_13`, `CSClosed`, `PointFinite`), Theorem 3.22, Theorem 1.6, tangent and local
faithfulness, the strong bundle `Fb` with Proposition 3.39, the label `L : StableMapLabel omS2 3 k
δ C` and the fibre representation `ιV` with `J = jStd` are variables.  The named hypotheses are:

* `h : CRProps Fb h339 ιV hd c` (Theorems 1.10, 1.11, 4.6: the Cauchy–Riemann section is
  sc-Fredholm);
* `hbump`, `hbd`: sc-smooth bump functions on `Z` and `∂Z = ∅` (in the torus cases these were
  proved from the shape of the charts, `t4f_admitsBumpFunctions`, `t4f_boundary`; here `C` is
  generic, so they are named);
* `hcs : GromovCompactness …` (p. 9, Remark 4.10);
* `o : OrientationRep …` with `ho` (the representative of the orientation is the model
  representative of `∂̄_J`) and `hidx : Index_4_6 o 6` (Theorem 1.11: `2c₁(A) + (2n − 6)(1 − g) +
  2k = 4 − 4 + 6 = 6`);
* `hev : Evaluation_ScSmooth E2 S2 … L` (p. 9: `ev ∘ Ψ` is sc-smooth on every uniformizer);
* `hsheet`: the sheet formula at `τ = p1Tau D` with value `ε · ∫ τ`, `ε = ±1` the sign of the
  orientation `o` against the complex orientation along the solution set.

## Readings

* The intended instance has `C` the full subcategory of stable maps (genus `0`, three marked
  points, class `[ℙ¹]`) on the union of the images of finitely many uniformizers with trivial
  isotropy (`t4gCat`, `t4gUC` of `GWMemoir.Torus4GlobUnion`): an open neighbourhood `Z'` of the
  solution set of `∂̄_J` in `Z_{[ℙ¹],0,3}`.  The integral depends only on a neighbourhood of the
  compact solution set; in the torus cases `Z'` was all of `Z_{A,g,k}`.
* `ε` is not computed: the orientation is an input, as in the torus cases.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {k : ℕ} {δ : ℝ} {k' : ℕ} {δ' : ℝ}
variable {C : GroupoidalCategory.{1}} {U : C.UniformizerConstruction} {CS : CSPred U}
  {h310 : U.HasClassUniformizers} {H : Theorem_3_13 U CS} {hCS : CSClosed U CS}
  {hPF : PointFinite U}
  {h322 : Theorem_3_22 U (gwTransitionData H hCS hPF)}
  {h16 : Theorem_1_6_sc U (gwTransitionData H hCS hPF) h310}
  {hTF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y}
  {hLF : ∀ (α : C.Obj), ∀ Ψ ∈ U.F α, IsLocallyFaithful Ψ}
  {V : (gwGCT h310 H hCS hPF h322 h16).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (gwPolyfoldConstruction h310 H hCS hPF h322 h16)}
  {h339 : Proposition_3_39 Fb} {L : StableMapLabel omS2 3 k δ C}
  {ιV : FibreRepresentation omS2 3 k δ L V.toBanachFunctor jStd k' δ'} {hd : DbarInDom ιV}
  {c : (ofProposition_3_39 Fb h339).BundleCoveringFamily}

/-! ## The value statement and the sheet formula at `τ = p1Tau D` -/

/-- **The value statement at `τ = p1Tau D`** with value `v`: for some control pair `(n, U')`,
every admissible perturbation inherited from the orientation `o` integrates `ev^*τ` to `v`. -/
def P1Value (h : CRProps Fb h339 ιV hd c)
    (o : OrientationRep (dbarSection hTF hLF Fb h339 ιV hd c h))
    (ev : ScMap (gwBundle hTF hLF Fb h339 c).polyfold (powClass E2 S2 3)) (D : P1DiscData)
    (v : ℝ) : Prop :=
  ∃ (n : V.groupoid.OrbitSpace → ℝ) (U' : Set C.OrbitSpace),
    (dbarSection hTF hLF Fb h339 ιV hd c h).1.ControlsCompactness n U' ∧
    ∀ P : OrientedPerturbation (dbarSection hTF hLF Fb h339 ιV hd c h).1 5,
      P.IsAdmissible n U' →
      IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P →
      P.integral (ScMap.pullback ev 6 (p1Tau D)) = v

/-- **The sheet formula at `τ = p1Tau D`** with value `v`: for every control pair, some
admissible perturbation inherited from `o` integrates `ev^*τ` to `v`. -/
def P1Sheet (h : CRProps Fb h339 ιV hd c)
    (o : OrientationRep (dbarSection hTF hLF Fb h339 ιV hd c h))
    (ev : ScMap (gwBundle hTF hLF Fb h339 c).polyfold (powClass E2 S2 3)) (D : P1DiscData)
    (v : ℝ) : Prop :=
  ∀ (n : V.groupoid.OrbitSpace → ℝ) (U' : Set C.OrbitSpace),
    (dbarSection hTF hLF Fb h339 ιV hd c h).1.ControlsCompactness n U' →
    ∃ P : OrientedPerturbation (dbarSection hTF hLF Fb h339 ιV hd c h).1 5,
      P.IsAdmissible n U' ∧
      IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P ∧
      P.integral (ScMap.pullback ev 6 (p1Tau D)) = v

/-- **The value from the sheet formula** (memoir p. 9; 2021 Theorem 16.6.6): with bump
functions, `∂Z = ∅`, Gromov compactness and an orientation of index `6`, the sheet formula with
value `v` for one admissible perturbation of each control pair gives the value `v` for every
admissible perturbation inherited from `o` of some control pair. -/
theorem p1Value_of_sheet (D : P1DiscData) (h : CRProps Fb h339 ιV hd c)
    (hbump : (gwBundle hTF hLF Fb h339 c).polyfold.AdmitsBumpFunctions)
    (hbd : (gwBundle hTF hLF Fb h339 c).polyfold.boundary = ∅)
    (hcs : GromovCompactness hTF hLF Fb h339 ιV hd c h)
    (o : OrientationRep (dbarSection hTF hLF Fb h339 ιV hd c h))
    (ho : o.a = sectionRepOfFunctor (gwStructure hTF hLF Fb h339 c) rfl _
      (dbarFunctor_mem_fredholm h).1)
    (hidx : Index_4_6 o 6)
    (ev : ScMap (gwBundle hTF hLF Fb h339 c).polyfold (powClass E2 S2 3)) {v : ℝ}
    (hsheet : P1Sheet h o ev D v) : P1Value h o ev D v := by
  obtain ⟨n, U', hC, -, hwd⟩ := memoir_theorem_1_12 h hbump hbd hcs (m' := 5) o ho hidx ev
  refine ⟨n, U', hC, fun P hP0 hPi => ?_⟩
  obtain ⟨P₁, h1, h1i, hv⟩ := hsheet n U' hC
  have key := hwd P P₁ hP0 hPi h1 h1i (p1Tau D) (p1Tau_d D) 0
  rw [map_zero, add_zero] at key
  exact key.trans hv

/-! ## The theorem -/

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])` from named inputs** (p. 9).

For a strong bundle `W → Z` (Theorem 1.10) over the stable maps of genus `0` with three marked
points into `(S², ω, j)`, with the Cauchy–Riemann properties (`CRProps`), sc-smooth bump
functions, `∂Z = ∅`, Gromov compactness, an orientation `o` of the model representative with
index `6`, the sc-smooth evaluation `ev = (ev₁, ev₂, ev₃) : Z → (S²)³`, and the sheet formula at
`τ = pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃` with value `ε · ∫ τ`, `ε = ±1`: bump functions and `∂Z = ∅`
hold, and there is a control pair `(n, U')` such that every admissible perturbation inherited
from `o` gives `∫_{S(∂̄_J, P)} ev^*τ = ε · 1`, which is not `0`. -/
theorem memoir_theorem_1_12_p1_of_inputs (D : P1DiscData) (h : CRProps Fb h339 ιV hd c)
    (hbump : (gwBundle hTF hLF Fb h339 c).polyfold.AdmitsBumpFunctions)
    (hbd : (gwBundle hTF hLF Fb h339 c).polyfold.boundary = ∅)
    (hcs : GromovCompactness hTF hLF Fb h339 ιV hd c h)
    (o : OrientationRep (dbarSection hTF hLF Fb h339 ιV hd c h))
    (ho : o.a = sectionRepOfFunctor (gwStructure hTF hLF Fb h339 c) rfl _
      (dbarFunctor_mem_fredholm h).1)
    (hidx : Index_4_6 o 6)
    (hev : Evaluation_ScSmooth E2 S2 h310 H hCS hPF h322 h16 L)
    (hsheet : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ P1Sheet h o (gwEv hev c) D (ε * D.mass)) :
    (gwBundle hTF hLF Fb h339 c).polyfold.AdmitsBumpFunctions ∧
    (gwBundle hTF hLF Fb h339 c).polyfold.boundary = ∅ ∧
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ P1Value h o (gwEv hev c) D (ε * 1) ∧ ε * 1 ≠ 0 := by
  obtain ⟨ε, hε, hs⟩ := hsheet
  rw [D.mass_eq_one] at hs
  refine ⟨hbump, hbd, ε, hε, p1Value_of_sheet D h hbump hbd hcs o ho hidx _ hs, ?_⟩
  rw [mul_one]
  rcases hε with rfl | rfl <;> norm_num

end GWMemoir
