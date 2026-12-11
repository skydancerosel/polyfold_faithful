import GWMemoir.P1Int3
import GWMemoir.P1Inputs
import GWMemoir.Torus4ZL2

/-!
# Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])` from a family of solutions over `Conf₃`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Q = ℙ¹ = S²`, `ev = (ev₁, ev₂, ev₃)` and `τ = pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃` (`p1Tau D`); read
through the 2021 book, Theorem 16.6.6 (p. 739), Definitions 15.2.1, 15.3.5 and 15.4.2, and
Theorem 9.5.4 (p. 438).

On the model `S = gwStructure` of the strong bundle `W → Z` with the Cauchy–Riemann functor
`F = dbarFunctor` and the evaluation `f = p1EvF` (the map of `gwEv`):

* `P1SmFamily`: a map `obj : (E2)³ → S.Obj` whose values at the triples of distinct points
  (`χ̂³`-coordinates of `Conf₃`) are solutions with trivial isotropy and `ev(obj y) = χ̂⁻¹ ∘ y`,
  with `π ∘ obj` continuous, and near each `obj y₀` the solutions are the `obj p`, `p` close to
  `y₀`, with the reading `P1SmChartAt` of the sheet in the model.  The smooth chart `O_sm` with the
  solutions `Ψ_sm(p, 0)` (`GWMemoir.P1SmUnif`, `GWMemoir.P1Ev`) is the intended source.
* `P1SolCover`: every solution `x` whose three marked points have distinct images in the domain of
  `χ̂` is isomorphic to some `obj y`.  A nodal solution of class `[ℙ¹]` has a constant (ghost)
  component carrying at least two of the marked points, so its image under `ev` lies in the big
  diagonal; the intended source is the description of the smooth solutions as the Möbius maps
  (`GWMemoir.P1Mob`).
* **`p1_sheet_of_smooth`**: with transversality and general position of `(F, Λ₀)` in the model,
  the sheet formula `P1Sheet` at `ε · mass D` for one sign `ε = ±1` (the unperturbed solution set
  `Λ₀ ∘ F` for every control pair, `trivialSolutionSet`, and `p1_integral_of_obj`).
* **`memoir_theorem_1_12_p1_of_smooth`**: `memoir_theorem_1_12_p1_of_inputs` with the sheet formula
  replaced by `P1SmFamily`, `P1SolCover`, transversality and general position.

The sign `ε` is the sign of the canonical orientation `T̂` of `(F, o)` against the coordinates
`χ̂³` along the solutions `obj y`; it is constant on `p1Omega D` by connectedness
(`p1_sign_const`), so no orientation hypothesis enters.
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

variable (hTF hLF Fb h339 L ιV hd c)

/-- **`f = (ev₁, ev₂, ev₃)` on the objects of the model** (the map of `gwEv`). -/
abbrev p1EvF : (gwStructure hTF hLF Fb h339 c).A.Obj → ULift.{1} (Fin 3 → S2) :=
  fun x => ULift.up (evObj L ((gwPolyfoldConstruction h310 H hCS hPF h322 h16).modelObjMap
    c.base.Ψ x))

/-- The sc-smoothness of `p1EvF` (`hev`). -/
lemma p1EvF_isScSmoothMap (hev : Evaluation_ScSmooth E2 S2 h310 H hCS hPF h322 h16 L) :
    (gwStructure hTF hLF Fb h339 c).toPolyfoldStructure.X.X.PObj.IsScSmoothMap
      (powMPolyfold E2 S2 3) (p1EvF hTF hLF Fb h339 L c) :=
  (MPolyfold.isScSmoothMap_sigma_iff _).2 fun _ => hev _

/-- `p1EvF` is invariant under the morphisms of the model. -/
lemma p1EvF_inv (φ : (gwStructure hTF hLF Fb h339 c).toPolyfoldStructure.X.Mor) :
    p1EvF hTF hLF Fb h339 L c ((gwStructure hTF hLF Fb h339 c).toPolyfoldStructure.X.X.src φ) =
      p1EvF hTF hLF Fb h339 L c ((gwStructure hTF hLF Fb h339 c).toPolyfoldStructure.X.X.tgt φ) :=
  congrArg ULift.up
    ((congrArg (evObj L)
      (((gwPolyfoldConstruction h310 H hCS hPF h322 h16).modelFunctor c.base.Ψ).src_mor
        φ).symm).trans
    ((evObj_src_eq_tgt L _).trans (congrArg (evObj L)
      (((gwPolyfoldConstruction h310 H hCS hPF h322 h16).modelFunctor c.base.Ψ).tgt_mor φ))))

/-- The solution set `{F = 0}` of the Cauchy–Riemann functor in the model. -/
abbrev p1Zeros : Set (gwStructure hTF hLF Fb h339 c).A.Obj :=
  {x | dbarFunctor Fb h339 ιV hd c x = fiberZero (gwStructure hTF hLF Fb h339 c).A.P x}

/-- **(a) The family of solutions over `Conf₃`** (the smooth chart): `obj y` for `y` a triple of
distinct points of `E2` (the `χ̂³`-coordinates of a point of `Conf₃`) is a solution of
`∂̄_J` with trivial isotropy and `ev(obj y) = χ̂⁻¹ ∘ y`; `π ∘ obj` is continuous on `Conf₃`; and
for every `ε > 0` there are `0 < r ≤ ε` and an open `W₀ ∋ obj y₀` in which the solutions are the
`obj p`, `|p − y₀| < r`, with graph charts of the sheet reading `T(ev)` as `(Dχ̂³)⁻¹ B`
(`P1SmChartAt`). -/
def P1SmFamily (hev : Evaluation_ScSmooth E2 S2 h310 H hCS hPF h322 h16 L)
    (obj : (Fin 3 → E2) → (gwStructure hTF hLF Fb h339 c).A.Obj) : Prop :=
  (∀ y, Injective y → obj y ∈ p1Zeros hTF hLF Fb h339 L ιV hd c) ∧
  (∀ y, Injective y →
    Nat.card ((gwStructure hTF hLF Fb h339 c).A.X.Isotropy (obj y)) = 1) ∧
  (∀ y, Injective y → (p1EvF hTF hLF Fb h339 L c (obj y)).down = fun i => t4fChi.symm (y i)) ∧
  ContinuousOn (fun y => (gwStructure hTF hLF Fb h339 c).A.X.π (obj y)) {y | Injective y} ∧
  ∀ y₀, Injective y₀ → ∀ ε > 0, ∃ r, 0 < r ∧ r ≤ ε ∧
    ∃ W₀ : Set (gwStructure hTF hLF Fb h339 c).A.Obj, IsOpen W₀ ∧ obj y₀ ∈ W₀ ∧
      (∀ y ∈ p1Zeros hTF hLF Fb h339 L ιV hd c ∩ W₀, ∃ p ∈ Metric.ball y₀ r, obj p = y) ∧
      P1SmChartAt (gwStructure hTF hLF Fb h339 c) (p1EvF_isScSmoothMap hTF hLF Fb h339 L c hev)
        (dbarFunctor Fb h339 ιV hd c) (zeroMultisection (gwStructure hTF hLF Fb h339 c).A)
        (p1Zeros hTF hLF Fb h339 L ιV hd c) obj y₀ r W₀

/-- **(b) The solutions with three distinct marked images are the `obj y`**: every solution `x`
of `∂̄_J` in the model with `ev(x)` a triple of distinct points in the domain of `χ̂` has
`|x| = |obj y|` for a triple `y` of distinct points. -/
def P1SolCover (obj : (Fin 3 → E2) → (gwStructure hTF hLF Fb h339 c).A.Obj) : Prop :=
  ∀ x ∈ p1Zeros hTF hLF Fb h339 L ιV hd c, Injective (p1EvF hTF hLF Fb h339 L c x).down →
    (∀ i, (p1EvF hTF hLF Fb h339 L c x).down i ∈ t4fChi.source) →
      ∃ y, Injective y ∧ (gwStructure hTF hLF Fb h339 c).A.X.π (obj y) =
        (gwStructure hTF hLF Fb h339 c).A.X.π x

variable {hTF hLF Fb h339 L ιV hd c}

set_option maxHeartbeats 1000000 in -- the model of the orientation
/-- **The sheet formula at `ε · mass D` from the family of solutions** (2021 Theorem 16.6.6 with
Corollary 15.3.10 (1), Definition 15.4.2 and Theorem 9.5.4): if `(∂̄_J, Λ₀)` is transversal and in
general position in the model, the unperturbed solution set `Λ₀ ∘ ∂̄_J` with the inherited
orientation is admissible for every control pair, and from `P1SmFamily` and `P1SolCover` its
integral of `ev^*τ_D` is `ε · mass D` for one sign `ε = ±1` (`p1_integral_of_obj`). -/
theorem p1_sheet_of_smooth (D : P1DiscData) (h : CRProps Fb h339 ιV hd c)
    (hbump : (gwBundle hTF hLF Fb h339 c).polyfold.AdmitsBumpFunctions)
    (hbd : (gwBundle hTF hLF Fb h339 c).polyfold.boundary = ∅)
    (o : OrientationRep (dbarSection hTF hLF Fb h339 ιV hd c h))
    (ho : o.a = sectionRepOfFunctor (gwStructure hTF hLF Fb h339 c) rfl _
      (dbarFunctor_mem_fredholm h).1)
    (hidx : Index_4_6 o 6)
    (hev : Evaluation_ScSmooth E2 S2 h310 H hCS hPF h322 h16 L)
    (htr : IsTransversal (A := (gwStructure hTF hLF Fb h339 c).A) (dbarFunctor Fb h339 ιV hd c)
      (zeroMultisection (gwStructure hTF hLF Fb h339 c).A))
    (hgp : IsInGeneralPosition (gwStructure hTF hLF Fb h339 c).A (dbarFunctor Fb h339 ιV hd c)
      (zeroMultisection (gwStructure hTF hLF Fb h339 c).A))
    (obj : (Fin 3 → E2) → (gwStructure hTF hLF Fb h339 c).A.Obj)
    (ha : P1SmFamily hTF hLF Fb h339 L ιV hd c hev obj)
    (hb : P1SolCover hTF hLF Fb h339 L ιV hd c obj) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ P1Sheet h o (gwEv hev c) D (ε * D.mass) := by
  obtain ⟨hZ, hiso, hevo, hc, hloc⟩ := ha
  cases o with
  | mk a ha' hF hsec t hot oo hoo =>
  dsimp only at ho
  subst ho
  set o : OrientationRep (dbarSection hTF hLF Fb h339 ιV hd c h) :=
    ⟨_, ha', hF, hsec, t, hot, oo, hoo⟩ with hodef
  have HI : CanonicalInput_all o (5 + 1) :=
    ⟨(memoir_theorem_1_11 hTF hLF Fb h339 ιV hd c h).1, hidx⟩
  by_cases hex : ∃ (n : V.groupoid.OrbitSpace → ℝ) (U' : Set C.OrbitSpace),
      (dbarSection hTF hLF Fb h339 ιV hd c h).1.ControlsCompactness n U'
  · obtain ⟨n₀, U₀, hcc₀⟩ := hex
    obtain ⟨ε, hε, hint⟩ := p1_integral_of_obj (gwStructure hTF hLF Fb h339 c)
      (toPolyfoldStructure_mem o.a.hS) (p1EvF_isScSmoothMap hTF hLF Fb h339 L c hev)
      (p1EvF_inv hTF hLF Fb h339 L c) (Gm := evOrbit L) (fun _ => rfl)
      (trivialPerturbation hbump hbd hcc₀.1 hcc₀.2.1 hcc₀ o HI htr) rfl hF.2 hsec oo
      (trivialPerturbation_isCanonical hbump hbd hcc₀.1 hcc₀.2.1 hcc₀ o HI htr).2
      (t4zl_theta_indicator hF.1.1.1) obj hZ hiso hevo hc hloc hb D
    refine ⟨ε, hε, fun n U' hcc => ⟨trivialSolutionSet hbump hbd hcc.1 hcc.2.1 hcc o HI htr,
      trivialSolutionSet_isAdmissible _ _ _ _ _ _ _ _ hgp,
      trivialSolutionSet_isInheritedFrom _ _ _ _ _ _ _ _, ?_⟩⟩
    exact (trivialSolutionSet_integral_eq _ _ _ _ _ _ _ _ _).trans hint
  · exact ⟨1, Or.inl rfl, fun n U' hcc => absurd ⟨n, U', hcc⟩ hex⟩

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])` from the family of solutions** (p. 9;
`memoir_theorem_1_12_p1_of_inputs` with the sheet formula from `p1_sheet_of_smooth`): with the
named inputs of `memoir_theorem_1_12_p1_of_inputs` other than the sheet formula, transversality
and general position of `(∂̄_J, Λ₀)` in the model, (a) `P1SmFamily` and (b) `P1SolCover`, bump
functions and `∂Z = ∅` hold, and for one sign `ε = ±1` there is a control pair such that every
admissible perturbation inherited from `o` gives `∫_{S(∂̄_J, P)} ev^*τ = ε · 1 ≠ 0`. -/
theorem memoir_theorem_1_12_p1_of_smooth (D : P1DiscData) (h : CRProps Fb h339 ιV hd c)
    (hbump : (gwBundle hTF hLF Fb h339 c).polyfold.AdmitsBumpFunctions)
    (hbd : (gwBundle hTF hLF Fb h339 c).polyfold.boundary = ∅)
    (hcs : GromovCompactness hTF hLF Fb h339 ιV hd c h)
    (o : OrientationRep (dbarSection hTF hLF Fb h339 ιV hd c h))
    (ho : o.a = sectionRepOfFunctor (gwStructure hTF hLF Fb h339 c) rfl _
      (dbarFunctor_mem_fredholm h).1)
    (hidx : Index_4_6 o 6)
    (hev : Evaluation_ScSmooth E2 S2 h310 H hCS hPF h322 h16 L)
    (htr : IsTransversal (A := (gwStructure hTF hLF Fb h339 c).A) (dbarFunctor Fb h339 ιV hd c)
      (zeroMultisection (gwStructure hTF hLF Fb h339 c).A))
    (hgp : IsInGeneralPosition (gwStructure hTF hLF Fb h339 c).A (dbarFunctor Fb h339 ιV hd c)
      (zeroMultisection (gwStructure hTF hLF Fb h339 c).A))
    (obj : (Fin 3 → E2) → (gwStructure hTF hLF Fb h339 c).A.Obj)
    (ha : P1SmFamily hTF hLF Fb h339 L ιV hd c hev obj)
    (hb : P1SolCover hTF hLF Fb h339 L ιV hd c obj) :
    (gwBundle hTF hLF Fb h339 c).polyfold.AdmitsBumpFunctions ∧
    (gwBundle hTF hLF Fb h339 c).polyfold.boundary = ∅ ∧
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ P1Value h o (gwEv hev c) D (ε * 1) ∧ ε * 1 ≠ 0 :=
  memoir_theorem_1_12_p1_of_inputs D h hbump hbd hcs o ho hidx hev
    (p1_sheet_of_smooth D h hbump hbd o ho hidx hev htr hgp obj ha hb)

end GWMemoir
