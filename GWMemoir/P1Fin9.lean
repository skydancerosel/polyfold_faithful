import GWMemoir.P1Fin8

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: the invariant is `1`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9); 2021
book, Definition 16.6.3 and Theorem 16.6.6 (pp. 736–739).

`memoir_theorem_1_12_p1_main8` in the words of p. 9.  `P1fbModel` is a strong polyfold bundle
`W → Z` over the stable maps of a covering family of charts, with complex linear transitions;
`M.Z`, `M.dbar`, `M.ev`, `M.orient` are its polyfold, the Cauchy–Riemann section `∂̄_J`, the
evaluation `ev = (ev₁, ev₂, ev₃) : Z → (S²)³` and the natural orientation.

## Main results

* `p1fb_compact_of_controls`: the solution set is compact if some `(n, U)` controls compactness;
* **`p1fb_indep`**: a value of the invariant for one control pair is its value for every control
  pair, and admissible perturbations exist for every control pair, if the unperturbed section is
  transversal and in general position;
* `p1fb_value_all`: `P1Value` for all disc data gives the value for every control pair;
* `P1fbModel`; **`p1fb_model_value`**: on every model with an orientation `∫ ev^*τ = 1` over every
  admissible perturbed solution set, for every control pair, with no further hypotheses;
* `p1fb_exists_model`: a model with the natural orientation exists, from (A)–(D);
* **`p1fb_invariant_eq_one`**: Theorem 1.12 with the value `1`, from (A)–(D).

The forms `αᵢ` of `P1DiscData` are normalised by `∫ αᵢ = 1` for the complex orientation of `S²`
(`p1_alpha_positive`, `GWMemoir.P1OrSign`), so the value has the sign of the memoir.
The fibre class of the `(0,1)`-forms is `(k', δ') = (2, δ₀)`, that of the stable maps `(3, δ₀)`
(memoir p. 7).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization

noncomputable section

namespace GWMemoir

/-! ## 1. The independence of the control pair -/

section Gen

open StrongPolyfoldBundleStructure

universe u

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z] {p : Y → Z}
  {c : StrongPolyfoldBundle p}

/-- **The solution set is compact if some `(n, U)` controls compactness**: it is closed and lies
in `{z ∈ U | n(f(z)) ≤ 1}`. -/
theorem p1fb_compact_of_controls {s : FredholmSection c} {n : Y → ℝ} {U : Set Z}
    (h : s.1.ControlsCompactness n U) : s.1.HasCompactSolutionSet := by
  obtain ⟨a, ha⟩ := Quotient.exists_rep s.1
  have hF := (s.1.isFredholm_iff.1 s.2) a ha
  have h' : ControlsCompactness a.S.A a.F (a.S.normOf n) (a.g ⁻¹' U) :=
    (a.controlsCompactness_iff h.1 h.2.1).1 (by rw [ha]; exact h)
  rw [← ha, a.hasCompactSolutionSet_iff]
  have hsat : a.S.A.X.IsSaturated (solutionSet a.S.A.P a.F) := by
    refine a.S.A.X.isSaturated_iff.2 fun φ hφ => ?_
    have e : a.g (a.S.A.X.tgt φ) = a.g (a.S.A.X.src φ) :=
      congrArg a.S.γ ((GroupoidStr.π_eq_π_iff _).2 ⟨φ, rfl, rfl⟩).symm
    have h2 : ScSection.toFun (c := c) ⟦a⟧ (a.g (a.S.A.X.tgt φ)) =
        c.zeroAt (a.g (a.S.A.X.tgt φ)) := by
      have h3 : a.g (a.S.A.X.src φ) ∈ ScSection.solutionSet (c := c) ⟦a⟧ := by
        rw [a.solutionSet_eq]
        exact ⟨_, hφ, rfl⟩
      rw [e]
      exact h3
    change a.f (a.g _) = _ at h2
    rw [a.comm, zeroAt_eq_of_mem a.hS, a.S.zeroAt_eq rfl] at h2
    have h4 := π_eq_fiberZero_iff (a.S.Γ.injective h2)
    rwa [a.isSection_F] at h4
  have hcl : IsClosed (a.S.A.X.π '' solutionSet a.S.A.P a.F) := by
    refine (isQuotientMap_quot_mk.isClosed_preimage).1 ?_
    change IsClosed (a.S.A.X.π ⁻¹' _)
    rw [hsat]
    exact isClosed_solutionSet hF.1.1
  refine h'.2.2.2.2.of_isClosed_subset hcl ((image_mono fun x hx => ?_).trans subset_closure)
  refine ⟨h'.2.2.2.1 hx, ?_⟩
  have hx' : a.F x = fiberZero a.S.A.P x := hx
  rw [hx']
  exact h'.1.isAuxNorm.auxLe_fiberZero x zero_le_one

/-- **The invariant does not depend on the control pair**, when the unperturbed section is
transversal and in general position: a value for one control pair is the value for all, and
admissible perturbations with the inherited orientation exist for all. -/
theorem p1fb_indep (hbump : c.polyfold.AdmitsBumpFunctions) (hbd : c.polyfold.boundary = ∅)
    {s : FredholmSection c} {m : ℕ} (o : OrientationRep s) (H : CanonicalInput_all o (m + 1))
    (htr : IsTransversal o.a.F (zeroMultisection o.a.S.A))
    (hgp : IsInGeneralPosition o.a.S.A o.a.F (zeroMultisection o.a.S.A))
    {τ : ScForm c.polyfold (m + 1)} (hτ : ScForm.d τ = 0) {v : ℝ} {n₀ : Y → ℝ} {U₀ : Set Z}
    (h₀ : s.1.ControlsCompactness n₀ U₀)
    (hv : ∀ P : OrientedPerturbation s.1 m, P.IsAdmissible n₀ U₀ →
      IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P →
        P.integral τ = v) {n : Y → ℝ} {U : Set Z} (h : s.1.ControlsCompactness n U) :
    (∃ P : OrientedPerturbation s.1 m, P.IsAdmissible n U ∧
      IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P) ∧
    ∀ P : OrientedPerturbation s.1 m, P.IsAdmissible n U →
      IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P →
        P.integral τ = v := by
  have e : trivialSolutionSet hbump hbd h.1 h.2.1 h o H htr =
      trivialSolutionSet hbump hbd h₀.1 h₀.2.1 h₀ o H htr := rfl
  have a1 := trivialSolutionSet_isAdmissible hbump hbd h.1 h.2.1 h o H htr hgp
  have i1 := trivialSolutionSet_isInheritedFrom hbump hbd h.1 h.2.1 h o H htr
  have hv0 := hv _ (trivialSolutionSet_isAdmissible hbump hbd h₀.1 h₀.2.1 h₀ o H htr hgp)
    (trivialSolutionSet_isInheritedFrom hbump hbd h₀.1 h₀.2.1 h₀ o H htr)
  refine ⟨⟨_, a1, i1⟩, fun P hP hi => ?_⟩
  refine ((theorem_16_6_6_canonical_wellDefined_all hbump hbd (p1fb_compact_of_controls h) h.1
    h.2.1 h H).2 P _ hP hi a1 i1 τ hτ).1.trans ?_
  rw [e]
  exact hv0

end Gen

section GW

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

/-- **The value for every control pair**: under `P1Value` for all disc data, with the unperturbed
section transversal and in general position, the solution set is compact, control pairs exist, and
for every one of them admissible perturbations inherited from `o` exist and give the value `v`. -/
theorem p1fb_value_all (h : CRProps Fb h339 ιV hd c)
    (hbump : (gwBundle hTF hLF Fb h339 c).polyfold.AdmitsBumpFunctions)
    (hbd : (gwBundle hTF hLF Fb h339 c).polyfold.boundary = ∅)
    (o : OrientationRep (dbarSection hTF hLF Fb h339 ιV hd c h))
    (ho : o.a = sectionRepOfFunctor (gwStructure hTF hLF Fb h339 c) rfl _
      (dbarFunctor_mem_fredholm h).1)
    (hidx : Index_4_6 o 6)
    (ev : ScMap (gwBundle hTF hLF Fb h339 c).polyfold (powClass E2 S2 3))
    (htr : IsTransversal (A := (gwStructure hTF hLF Fb h339 c).A) (dbarFunctor Fb h339 ιV hd c)
      (zeroMultisection (gwStructure hTF hLF Fb h339 c).A))
    (hgp : IsInGeneralPosition (gwStructure hTF hLF Fb h339 c).A (dbarFunctor Fb h339 ιV hd c)
      (zeroMultisection (gwStructure hTF hLF Fb h339 c).A))
    {v : ℝ} (hv : ∀ D, P1Value h o ev D v) :
    (dbarSection hTF hLF Fb h339 ιV hd c h).1.HasCompactSolutionSet ∧
    (∃ (n : V.groupoid.OrbitSpace → ℝ) (U' : Set C.OrbitSpace),
      (dbarSection hTF hLF Fb h339 ιV hd c h).1.ControlsCompactness n U') ∧
    ∀ (n : V.groupoid.OrbitSpace → ℝ) (U' : Set C.OrbitSpace),
      (dbarSection hTF hLF Fb h339 ιV hd c h).1.ControlsCompactness n U' →
      (∃ P : OrientedPerturbation (dbarSection hTF hLF Fb h339 ιV hd c h).1 5,
        P.IsAdmissible n U' ∧
          IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P) ∧
      ∀ P : OrientedPerturbation (dbarSection hTF hLF Fb h339 ιV hd c h).1 5,
        (P.IsAdmissible n U' ∧
          IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) o P) →
        ∀ D : P1DiscData, P.integral (ScMap.pullback ev 6 (p1Tau D)) = v := by
  cases o with
  | mk a ha' hF hsec t hot oo hoo =>
  dsimp only at ho
  subst ho
  set o : OrientationRep (dbarSection hTF hLF Fb h339 ιV hd c h) :=
    ⟨_, ha', hF, hsec, t, hot, oo, hoo⟩ with hodef
  have HI : CanonicalInput_all o (5 + 1) :=
    ⟨(memoir_theorem_1_11 hTF hLF Fb h339 ιV hd c h).1, hidx⟩
  obtain ⟨D₀⟩ := p1DiscData_nonempty
  obtain ⟨n₀, U₀, h₀, -⟩ := hv D₀
  have key := fun (D : P1DiscData) (n : V.groupoid.OrbitSpace → ℝ) (U' : Set C.OrbitSpace)
      (hc : (dbarSection hTF hLF Fb h339 ιV hd c h).1.ControlsCompactness n U') =>
    p1fb_indep hbump hbd o HI htr hgp (d_pullback_eq_zero ev (p1Tau_d D))
      (hv D).choose_spec.choose_spec.1 (hv D).choose_spec.choose_spec.2 hc
  exact ⟨p1fb_compact_of_controls h₀, ⟨n₀, U₀, h₀⟩, fun n U' hc =>
    ⟨(key D₀ n U' hc).1, fun P hP D => (key D n U' hc).2 P hP.1 hP.2⟩⟩

end GW

/-! ## 2. The model -/

/-- **A model of `W → Z` for `Z̄_{0,3}(ℙ¹, [ℙ¹])`**: a covering family of charts `F` with the
nodal parts of its transitions, and complex linear bundle transitions `T`. -/
structure P1fbModel where
  /-- The covering family of charts. -/
  F : P1FinFam
  near : P1IjNear F.D
  /-- The transitions between the charts. -/
  tr : P1fbIn F
  /-- The bundle transitions. -/
  T : P1fbCoc tr
  spec : P1fbSpec tr T
  cx : P1fbCx tr T

namespace P1fbModel

variable (M : P1fbModel)

/-- The strong polyfold bundle `W → Z` (memoir Theorem 1.10). -/
abbrev bundle := gwBundle (p1g2TF M.F.D) (p1g2LF M.F.D)
  (p1ordT.p1gbFb M.F.D M.tr.trans M.tr.h322 M.T M.spec)
  (p1ordT.p1gb_proposition_3_39 M.F.D M.tr.trans M.tr.h322 M.T M.spec)
  (p1ordT.p1gbCover M.F.D M.tr.trans M.tr.h322 M.T M.spec)

/-- The polyfold `Z`. -/
abbrev Z := M.bundle.polyfold

/-- The points of `Z`: the isomorphism classes of the stable maps in the images of the charts. -/
abbrev ZPt : Type 1 := (p1g2GCT M.F.D M.tr.trans M.tr.h322).toGroupoidStr.OrbitSpace

/-- The points of `W`. -/
abbrev WPt : Type 1 :=
  (mbV (p1gb_hcov M.F.D M.tr.trans M.tr.h322) M.T (p1gb_hG M.F.D M.tr.trans M.tr.h322)
    (p1g2SZ M.F.D M.tr.trans M.tr.h322) (p1gb_memS M.F.D M.tr.trans M.tr.h322)
    M.spec.1).groupoid.OrbitSpace

/-- The fibre representation: `∂̄_J α` as an element of the fibre `W_α`. -/
abbrev fibRep := p1ordT.p1gbFibRep M.F.D M.tr.trans M.tr.h322 M.T M.spec
  (p1gbAll_chartCR M.tr.nodal) 2 M.F.D.d

/-- **`∂̄_J` is given in the charts by sc-Fredholm sections** (memoir Propositions 4.7, 4.23,
4.25). -/
theorem crProps : CRProps (p1ordT.p1gbFb M.F.D M.tr.trans M.tr.h322 M.T M.spec)
    (p1ordT.p1gb_proposition_3_39 M.F.D M.tr.trans M.tr.h322 M.T M.spec) M.fibRep
    (p1ordT.p1gbFibRep_dbarInDom M.F.D M.tr.trans M.tr.h322 M.T M.spec
      (p1gbAll_chartCR M.tr.nodal) 2 M.F.D.d)
    (p1ordT.p1gbCover M.F.D M.tr.trans M.tr.h322 M.T M.spec) :=
  p1ordT.p1gb_crProps M.F.D M.tr.trans M.tr.h322 M.T M.spec (p1gbAll_chartCR M.tr.nodal) 2 M.F.D.d

/-- **The Cauchy–Riemann section `∂̄_J` of `W → Z`**, `J = jStd` (memoir Theorem 1.11). -/
abbrev dbar : FredholmSection M.bundle :=
  dbarSection (p1g2TF M.F.D) (p1g2LF M.F.D) _ _ _ _ _ M.crProps

/-- **The evaluation `ev = (ev₁, ev₂, ev₃) : Z → (S²)³`** at the marked points. -/
abbrev ev : ScMap M.Z (powClass E2 S2 3) :=
  gwEv (p1inp_evaluation M.F.D M.tr.trans M.tr.h322) _

/-- **`ev` takes the class of a stable map `u` to `(u(z₁), u(z₂), u(z₃))`.** -/
theorem ev_toFun : M.ev.toFun = evOrbit (p1gbLabel M.F.D) := toFun_gwEv _ _

/-- **`∂̄_J` has the natural orientation**: a continuous orientation, invariant under the
morphisms, which is the complex one at the maps `(p, 0)` of the smooth chart. -/
abbrev Oriented : Prop := P1fbOrM M.tr M.T M.spec 2 M.F.D.d

/-- **The natural orientation of `∂̄_J`** (memoir Theorem 1.11 = Theorem 4.6). -/
abbrev orient (h : M.Oriented) : OrientationRep M.dbar :=
  p1ordT.p1oriRep M.F.D M.tr.trans M.tr.h322 M.tr.nodal M.T M.spec 2 M.F.D.d h

/-- **An admissible perturbation of `(∂̄_J, o)` for the control pair `(n, U)`** (2021 p. 739): an
oriented compact perturbed solution set `S(∂̄_J, λ)` of dimension `6`, `λ` controlled by `(n, U)`
and in general position, with the orientation inherited from the natural one. -/
def Admissible (h : M.Oriented) (n : M.WPt → ℝ) (U : Set M.ZPt)
    (P : OrientedPerturbation M.dbar.1 5) : Prop :=
  P.IsAdmissible n U ∧
    IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P) (M.orient h) P

end P1fbModel

/-! ## 3. The value -/

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The invariant on a model with the natural orientation**: bump functions, `∂Z = ∅`, a compact
solution set, index `6`, control pairs exist, and for every control pair admissible perturbations
exist and all of them give `∫_{S(∂̄_J, λ)} ev^*(pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃) = 1`. -/
theorem p1fb_model_value (M : P1fbModel) (h : M.Oriented) :
    M.Z.AdmitsBumpFunctions ∧ M.Z.boundary = ∅ ∧ M.dbar.1.HasCompactSolutionSet ∧
      Index_4_6 (M.orient h) 6 ∧
      (∃ (n : M.WPt → ℝ) (U : Set M.ZPt), M.dbar.1.ControlsCompactness n U) ∧
      ∀ (n : M.WPt → ℝ) (U : Set M.ZPt), M.dbar.1.ControlsCompactness n U →
        (∃ P, M.Admissible h n U P) ∧ ∀ P, M.Admissible h n U P → ∀ D : P1DiscData,
          P.integral (ScMap.pullback M.ev 6 (p1Tau D)) = 1 := by
  have ho := p1ordT.p1oriRep_a M.F.D M.tr.trans M.tr.h322 M.tr.nodal M.T M.spec 2 M.F.D.d h
  have hidx : Index_4_6 (M.orient h) 6 := p1ordT.p1gb_index_4_6 M.F.D M.tr.trans M.tr.h322 M.T
    M.spec (p1gbAll_chartCR M.tr.nodal) 2 M.F.D.d (M.orient h) ho
  have htg := (p1ordT.p1fin_nf_trGP M.F M.tr.trans M.tr.h322 M.T M.spec 2 M.F.D.d).2
  have key := fun D => memoir_theorem_1_12_p1_main6 M.F M.tr.NN M.tr.NC M.tr.TT M.tr.TC M.tr.CC
    M.T M.spec 2 M.F.D.d M.near D
    ((p1ordT.p1oh_glued_iff M.F.D M.tr.trans M.tr.h322 M.tr.nodal M.T M.spec 2 M.F.D.d).2 h)
  obtain ⟨D₀⟩ := p1DiscData_nonempty
  have hbump : M.Z.AdmitsBumpFunctions := (key D₀).1
  have hbd : M.Z.boundary = ∅ := (key D₀).2.1
  have hv : ∀ D : P1DiscData, P1Value M.crProps (M.orient h) M.ev D 1 := fun D => (key D).2.2.1
  obtain ⟨h1, h2, h3⟩ := p1fb_value_all M.crProps hbump hbd (M.orient h) ho hidx M.ev htg.1 htg.2
    hv
  refine ⟨hbump, hbd, h1, hidx, h2, ?_⟩
  p1ord_exact_app h3

/-- **A model with the natural orientation exists**, from (A)–(D), with charts below all sizes. -/
theorem p1fb_exists_model
    (hNC : P1faSmall fun F => ∀ s j s' j', P1g10NCZero F.D s j s' j')
    (hCC : P1faSmall fun F => ∀ s j s' j', P1g2CLt s j s' j' → P1tcCC10 F.D s j s' j')
    (hC : P1faSmall fun F => ∀ (In : P1G2TransIn F.D)
      (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)),
      P1bx27HalvesC (NF := F.NF) (TF := F.TF) F.CF In h322 F.hrN F.hrT F.hrC)
    (hO : P1faSmall P1fbOri) (ρ : P1faSize) :
    ∃ M : P1fbModel, P1faFit ρ M.F ∧ M.Oriented := by
  obtain ⟨F, hF, h1, h2, h3, h4⟩ := (p1fa_small_near.and
    ((p1fb_small_in hNC hCC).and ((p1fb_small_trans hC).and hO))).exists_fit ρ
  obtain ⟨T, hTr, hJ⟩ := h3 h2
  exact ⟨⟨F, h1, h2, T, hTr, hJ⟩, hF,
    p1fb_orM_of h2 T hTr (k' := 2) (δ' := F.D.d)
      (p1fb_nodalOr_all h2 T hTr (h4 h2 T hTr hJ) _ _)⟩

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])` with the value
`Ψ^{ℙ¹}_{[ℙ¹],0,3}(α₁, α₂, α₃) = 1`** (p. 9), from (A)–(D): there is a strong polyfold bundle
`W → Z` over stable maps, `∂Z = ∅`, with the Cauchy–Riemann section `∂̄_J` naturally oriented, of
index `6` and with compact solution set, such that for every control pair `(n, U)` admissible
perturbations `λ` exist, and for all of them and all closed `2`-forms `αᵢ` of integral `1` supported
in disjoint discs of a common radius in one chart (`P1DiscData`), `∫_{S(∂̄_J, λ)} ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃ = 1`. -/
theorem p1fb_invariant_eq_one
    (hNC : P1faSmall fun F => ∀ s j s' j', P1g10NCZero F.D s j s' j')
    (hCC : P1faSmall fun F => ∀ s j s' j', P1g2CLt s j s' j' → P1tcCC10 F.D s j s' j')
    (hC : P1faSmall fun F => ∀ (In : P1G2TransIn F.D)
      (h322 : Theorem_3_22 (p1g2UC F.D) (p1g2TD F.D In)),
      P1bx27HalvesC (NF := F.NF) (TF := F.TF) F.CF In h322 F.hrN F.hrT F.hrC)
    (hO : P1faSmall P1fbOri) :
    ∃ (M : P1fbModel) (h : M.Oriented),
      M.Z.boundary = ∅ ∧ M.dbar.1.HasCompactSolutionSet ∧ Index_4_6 (M.orient h) 6 ∧
      (∃ (n : M.WPt → ℝ) (U : Set M.ZPt), M.dbar.1.ControlsCompactness n U) ∧
      ∀ (n : M.WPt → ℝ) (U : Set M.ZPt), M.dbar.1.ControlsCompactness n U →
        (∃ P, M.Admissible h n U P) ∧ ∀ P, M.Admissible h n U P → ∀ D : P1DiscData,
          P.integral (ScMap.pullback M.ev 6 (p1Tau D)) = 1 := by
  obtain ⟨M, -, h⟩ := p1fb_exists_model hNC hCC hC hO p1faOne
  exact ⟨M, h, (p1fb_model_value M h).2⟩

end GWMemoir
