import GWMemoir.P1GlobTrans
import GWMemoir.P1Int4
import GWMemoir.P1OrSm4
import GWMemoir.P1FinalBd
import GWMemoir.P1CptMain3

/-!
# Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])` with the value `1`, from the charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
genus `0`, three marked points and `Q = ℙ¹ = S²`, `ev = (ev₁, ev₂, ev₃)` and
`τ = pr₁^*α₁ ∧ pr₂^*α₂ ∧ pr₃^*α₃` (`p1Tau`); read through the 2021 book, Theorem 16.6.6
(p. 739) and Theorem 9.5.4 (p. 438).

The polyfold `Z` is the one of the family of charts `P1GData` (`GWMemoir.P1GlobData`) with the
transition inputs `P1GTransIn` (`GWMemoir.P1GlobTrans`).  On it:

* `∂Z = ∅` and the sc-smooth bump functions hold for every strong bundle over `Z`
  (`p1g_boundary`, `p1g_admitsBumpFunctions`, from `p1_boundary_of_charts`: every chart of the
  family is `P1ChartGood`);
* the sheet formula at `+ mass D` (`p1_sheet_of_smooth_pos`) holds when, in addition to the
  hypotheses of `p1_sheet_of_smooth`, the orientation `o` is carried at every `obj y₀` from the
  smooth chart (`P1OrCarried`, the form of `P1SmCarriedAt` of `GWMemoir.P1OrSm4`; it holds for
  the orientation pulled back from `O_sm` through local strong bundle isomorphisms,
  `p1SmCarriedAt_pullOrx`);
* **`memoir_theorem_1_12_p1_of_transitions`**: the value `1`.

## The inputs of `memoir_theorem_1_12_p1_of_transitions`

* the family of charts `D : P1GData nN nT nC` and the transition inputs `In : P1GTransIn D`
  (`P1TSmInvLoc`, the openness and the two local forms of the corner charts against `Ψ_sm`, and
  `P1gScLocOff` on the pairs of nodal charts of one kind and on `(N_s, C_{p1NMain s})`,
  `(T, C)`);
* Theorem 3.22 for the resulting transition data (`h322`; equivalently, `Z` is `T₃`,
  `p1g_theorem_3_22_iff`);
* the strong bundle `W → Z` (`V`, `Fb`, Proposition 3.39 `h339`, the label `L`, the fibre
  representation `ιV`, `hd`, the covering family `c`) with the Cauchy–Riemann properties
  `CRProps`;
* Gromov compactness `hcs` (from the families of `P1CptFamilies`,
  `memoir_theorem_1_12_p1_of_transitions_families`);
* the orientation `o` of the canonical representative with index `6` (`ho`, `hidx`);
* the sc-smoothness of `ev` (`hev`), transversality and general position of `(∂̄_J, Λ₀)` in the
  model (`htr`, `hgp`);
* the family of solutions over `Conf₃` (`P1SmFamily`), the description of the solutions with
  three distinct marked images (`P1SolCover`), and the orientation carried from the smooth chart
  along it (`P1OrCarried`).

Witnesses: `p1gData_nil` (a family of charts: the smooth chart alone), `p1g_transIn_nil` (the
transition inputs hold for it), and the forms of the inputs at a chart with itself
(`p1tst_invLoc_self`, `p1cst_fwd_inv_self`, `p1g_scLocOff_self`); `p1SmCarriedAt_pullOrx` for the
form of `P1OrCarried`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace MeasureTheory
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. The charts are `P1ChartGood` -/

section Good

variable {nN nT nC : ℕ} (D : P1GData nN nT nC)

/-- **Every chart of the family is `P1ChartGood`**: degeneracy index `0` and charts with
level-`0` norm dominated by a Hilbert norm. -/
theorem p1g_chartGood : ∀ i, P1ChartGood (p1gUnif D i).P
  | .sm => p1_chartGood_smUnif D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d
  | .N s j => p1_chartGood_npUnif D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
      isCutoff_stdCutoff s (D.hRN s j) (D.hSN s j) D.h1
  | .T j => p1_chartGood_trip1Unif D.CT D.hle isCutoff_stdCutoff (D.hΛT j) (D.hRT j) (D.hST j)
      D.hE D.hT1 (D.hΛo j) (D.hκT j) (D.hρT j)
  | .C s j => p1_chartGood_cornerUnif D.CC D.hC1 D.hL isCutoff_stdCutoff (D.hRC s j) (D.hDC s j)
      (p1cdTau s)

/-- Every uniformizer of the construction `p1gUC` is `P1ChartGood`. -/
theorem p1g_chartGood_F : ∀ α, ∀ Φ ∈ (p1gUC D).F α, P1ChartGood Φ.P :=
  p1_chartGood_t4gUC (p1g_chartGood D)

end Good

/-! ## 2. The sheet formula with the sign `+1` -/

section Pos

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
variable {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (GS : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {rs : ℝ} (hrs : 0 < rs)
  (hrR : rs ≤ p1SmRad hAs δs h0s hmonos) (ds : ℝ) (hδs : 0 < δs 0) (hrS : rs ≤ s2RegRad As)

/-- **An orientation `oS` of `S.A` is carried from the smooth chart along `obj`** (`oS` read
through `HEq`): for every `fS`-orientation `oo` equal to `oS`, at every `obj y₀`, `y₀` a triple of
distinct points, `oo` is a section orientation of `O_sm` with value `p1OrMz p₀` at `(p₀, 0)`
carried by a local strong bundle isomorphism (`P1SmCarriedAt`). -/
def P1OrCarriedS {Y Z : Type 1} [TopologicalSpace Y] [TopologicalSpace Z] {pr : Y → Z}
    (S : StrongPolyfoldBundleStructure pr)
    (f : S.toPolyfoldStructure.X.Obj → ULift.{1} (Fin 3 → S2)) (fS : S.A.Obj → S.A.W)
    {T : Type 1} (oS : T) (obj : (Fin 3 → E2) → S.A.Obj) : Prop :=
  ∀ (hfF : S.A.B.IsScFredholmSection fS) (hsec : S.A.B.HasScPlusSectionsThrough)
    (oo : ∀ y (hy : y ∈ S.A.X.PObj.smoothSet), Orx fS hfF y hy),
    HEq oo oS → ∀ y₀, Injective y₀ →
      P1SmCarriedAt hAs GS δs h0s hmonos hrs hrR ds hδs hrS S f hfF hsec oo (obj y₀)

/-- **The orientation `o` is carried from the smooth chart along `obj`**: `P1OrCarriedS` for the
section `∂̄_J` of the model and the orientation `o.o` of `o`. -/
def P1OrCarried (h : CRProps Fb h339 ιV hd c)
    (o : OrientationRep (dbarSection hTF hLF Fb h339 ιV hd c h))
    (obj : (Fin 3 → E2) → (gwStructure hTF hLF Fb h339 c).A.Obj) : Prop :=
  P1OrCarriedS hAs GS δs h0s hmonos hrs hrR ds hδs hrS (gwStructure hTF hLF Fb h339 c)
    (p1EvF hTF hLF Fb h339 L c) (dbarFunctor Fb h339 ιV hd c) o.o obj

set_option maxHeartbeats 1000000 in -- the model of the orientation
/-- **The sheet formula at `+ mass D`** (`p1_sheet_of_smooth` with `p1_integral_of_obj_carried`):
with the hypotheses of `p1_sheet_of_smooth` and the orientation carried from the smooth chart
along `obj` (`P1OrCarried`), for every control pair the unperturbed solution set with the
inherited orientation integrates `ev^*τ_D` to `mass D`. -/
theorem p1_sheet_of_smooth_pos (D : P1DiscData) (h : CRProps Fb h339 ιV hd c)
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
    (hb : P1SolCover hTF hLF Fb h339 L ιV hd c obj)
    (hcar : P1OrCarried hAs GS δs h0s hmonos hrs hrR ds hδs hrS h o obj) :
    P1Sheet h o (gwEv hev c) D D.mass := by
  obtain ⟨hZ, hiso, hevo, hc, hloc⟩ := ha
  cases o with
  | mk a ha' hF hsec t hot oo hoo =>
  dsimp only at ho
  subst ho
  set o : OrientationRep (dbarSection hTF hLF Fb h339 ιV hd c h) :=
    ⟨_, ha', hF, hsec, t, hot, oo, hoo⟩ with hodef
  have HI : CanonicalInput_all o (5 + 1) :=
    ⟨(memoir_theorem_1_11 hTF hLF Fb h339 ιV hd c h).1, hidx⟩
  intro n U' hcc
  have hint := p1_integral_of_obj_carried hAs GS δs h0s hmonos hrs hrR ds hδs hrS
    (gwStructure hTF hLF Fb h339 c) (p1EvF_isScSmoothMap hTF hLF Fb h339 L c hev)
    (toPolyfoldStructure_mem o.a.hS) (p1EvF_inv hTF hLF Fb h339 L c) (Gm := evOrbit L)
    (fun _ => rfl) (trivialPerturbation hbump hbd hcc.1 hcc.2.1 hcc o HI htr) rfl hF.2 hsec oo
    (trivialPerturbation_isCanonical hbump hbd hcc.1 hcc.2.1 hcc o HI htr).2
    (t4zl_theta_indicator hF.1.1.1) obj hZ hiso hevo hc hloc (hcar hF.2 hsec oo HEq.rfl) hb D
  exact ⟨trivialSolutionSet hbump hbd hcc.1 hcc.2.1 hcc o HI htr,
    trivialSolutionSet_isAdmissible _ _ _ _ _ _ _ _ hgp,
    trivialSolutionSet_isInheritedFrom _ _ _ _ _ _ _ _,
    (trivialSolutionSet_integral_eq _ _ _ _ _ _ _ _ _).trans hint⟩

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])` with the value `1`** on a general
construction: `memoir_theorem_1_12_p1_of_smooth` with the orientation carried from the smooth
chart (`P1OrCarried`), so that the sign is `+1`. -/
theorem memoir_theorem_1_12_p1_pos (D : P1DiscData) (h : CRProps Fb h339 ιV hd c)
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
    (hb : P1SolCover hTF hLF Fb h339 L ιV hd c obj)
    (hcar : P1OrCarried hAs GS δs h0s hmonos hrs hrR ds hδs hrS h o obj) :
    P1Value h o (gwEv hev c) D 1 := by
  have hs := p1_sheet_of_smooth_pos hAs GS δs h0s hmonos hrs hrR ds hδs hrS D h hbump hbd o ho
    hidx hev htr hgp obj ha hb hcar
  rw [D.mass_eq_one] at hs
  exact p1Value_of_sheet D h hbump hbd hcs o ho hidx _ hs

end Pos

/-! ## 3. The value `1` on the polyfold of the charts -/

section Final

variable {nN nT nC : ℕ} (D : P1GData nN nT nC) (In : P1GTransIn D)
  (h322 : Theorem_3_22 (p1gUC D) (p1gTD D In))
variable {k : ℕ} {δ : ℝ} {k' : ℕ} {δ' : ℝ}
  {V : (p1gGCT D In h322).VectorBundle}
  {Fb : V.StrongBundleUniformizerConstruction (p1gSZ D In h322)}
  {h339 : Proposition_3_39 Fb} {L : StableMapLabel omS2 3 k δ (p1gCat D)}
  {ιV : FibreRepresentation omS2 3 k δ L V.toBanachFunctor jStd k' δ'} {hd : DbarInDom ιV}
  {c : (ofProposition_3_39 Fb h339).BundleCoveringFamily}

/-- **`∂Z = ∅`** for every strong bundle over the polyfold of the charts. -/
theorem p1g_boundary :
    (gwBundle (p1gTF D) (p1gLF D) Fb h339 c).polyfold.boundary = ∅ :=
  p1_boundary_of_charts (p1g_chartGood_F D) c

/-- **`Z` admits sc-smooth bump functions** for every strong bundle over the polyfold of the
charts. -/
theorem p1g_admitsBumpFunctions :
    (gwBundle (p1gTF D) (p1gLF D) Fb h339 c).polyfold.AdmitsBumpFunctions :=
  p1_admitsBumpFunctions_of_charts (p1g_chartGood_F D) c

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
the polyfold built from the family of charts `D` with the transition inputs `In` and Theorem 3.22
(`h322`): for every strong bundle `W → Z` with the Cauchy–Riemann properties, Gromov
compactness, an orientation `o` of the canonical representative with index `6`, an sc-smooth
`ev`, transversality and general position of `(∂̄_J, Λ₀)` in the model, the family of solutions
over `Conf₃` (`P1SmFamily`), the description of the solutions with three distinct marked images
(`P1SolCover`) and the orientation carried from the smooth chart (`P1OrCarried`): `Z` admits
sc-smooth bump functions, `∂Z = ∅`, and there is a control pair such that every admissible
perturbation inherited from `o` gives `∫_{S(∂̄_J, P)} ev^*τ = 1`. -/
theorem memoir_theorem_1_12_p1_of_transitions (τD : P1DiscData)
    (h : CRProps Fb h339 ιV hd c)
    (hcs : GromovCompactness (p1gTF D) (p1gLF D) Fb h339 ιV hd c h)
    (o : OrientationRep (dbarSection (p1gTF D) (p1gLF D) Fb h339 ιV hd c h))
    (ho : o.a = sectionRepOfFunctor (gwStructure (p1gTF D) (p1gLF D) Fb h339 c) rfl _
      (dbarFunctor_mem_fredholm h).1)
    (hidx : Index_4_6 o 6)
    (hev : Evaluation_ScSmooth E2 S2 (p1g_hasClassUniformizers D) (p1g_theorem_3_13 D In)
      t4g_csClosed t4g_pointFinite h322 (p1g_theorem_1_6_sc D _) L)
    (htr : IsTransversal (A := (gwStructure (p1gTF D) (p1gLF D) Fb h339 c).A)
      (dbarFunctor Fb h339 ιV hd c)
      (zeroMultisection (gwStructure (p1gTF D) (p1gLF D) Fb h339 c).A))
    (hgp : IsInGeneralPosition (gwStructure (p1gTF D) (p1gLF D) Fb h339 c).A
      (dbarFunctor Fb h339 ιV hd c)
      (zeroMultisection (gwStructure (p1gTF D) (p1gLF D) Fb h339 c).A))
    (obj : (Fin 3 → E2) → (gwStructure (p1gTF D) (p1gLF D) Fb h339 c).A.Obj)
    (ha : P1SmFamily (p1gTF D) (p1gLF D) Fb h339 L ιV hd c hev obj)
    (hb : P1SolCover (p1gTF D) (p1gLF D) Fb h339 L ιV hd c obj)
    (hcar : P1OrCarried D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs D.rSm_le_reg
      h o obj) :
    (gwBundle (p1gTF D) (p1gLF D) Fb h339 c).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1gTF D) (p1gLF D) Fb h339 c).polyfold.boundary = ∅ ∧
    P1Value h o (gwEv hev c) τD 1 ∧ (1 : ℝ) ≠ 0 :=
  ⟨p1g_admitsBumpFunctions D In h322, p1g_boundary D In h322,
    memoir_theorem_1_12_p1_pos D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs
      D.rSm_le_reg τD h (p1g_admitsBumpFunctions D In h322) (p1g_boundary D In h322) hcs o ho
      hidx hev htr hgp obj ha hb hcar, one_ne_zero⟩

/-- **The same with Gromov compactness from the families** (`p1_gromovCompactness_of_families`):
the input `hcs` replaced by `P1CptFamilies`. -/
theorem memoir_theorem_1_12_p1_of_transitions_families (τD : P1DiscData)
    (h : CRProps Fb h339 ιV hd c)
    (F : P1CptFamilies (p1gTF D) (p1gLF D) Fb h339 L ιV hd c)
    (o : OrientationRep (dbarSection (p1gTF D) (p1gLF D) Fb h339 ιV hd c h))
    (ho : o.a = sectionRepOfFunctor (gwStructure (p1gTF D) (p1gLF D) Fb h339 c) rfl _
      (dbarFunctor_mem_fredholm h).1)
    (hidx : Index_4_6 o 6)
    (hev : Evaluation_ScSmooth E2 S2 (p1g_hasClassUniformizers D) (p1g_theorem_3_13 D In)
      t4g_csClosed t4g_pointFinite h322 (p1g_theorem_1_6_sc D _) L)
    (htr : IsTransversal (A := (gwStructure (p1gTF D) (p1gLF D) Fb h339 c).A)
      (dbarFunctor Fb h339 ιV hd c)
      (zeroMultisection (gwStructure (p1gTF D) (p1gLF D) Fb h339 c).A))
    (hgp : IsInGeneralPosition (gwStructure (p1gTF D) (p1gLF D) Fb h339 c).A
      (dbarFunctor Fb h339 ιV hd c)
      (zeroMultisection (gwStructure (p1gTF D) (p1gLF D) Fb h339 c).A))
    (obj : (Fin 3 → E2) → (gwStructure (p1gTF D) (p1gLF D) Fb h339 c).A.Obj)
    (ha : P1SmFamily (p1gTF D) (p1gLF D) Fb h339 L ιV hd c hev obj)
    (hb : P1SolCover (p1gTF D) (p1gLF D) Fb h339 L ιV hd c obj)
    (hcar : P1OrCarried D.hAs D.GS D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d D.hδs D.rSm_le_reg
      h o obj) :
    (gwBundle (p1gTF D) (p1gLF D) Fb h339 c).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1gTF D) (p1gLF D) Fb h339 c).polyfold.boundary = ∅ ∧
    P1Value h o (gwEv hev c) τD 1 ∧ (1 : ℝ) ≠ 0 :=
  memoir_theorem_1_12_p1_of_transitions D In h322 τD h (p1_gromovCompactness_of_families h F) o
    ho hidx hev htr hgp obj ha hb hcar

end Final

/-! ## 4. Witnesses -/

section Witness

/-- **A family of charts exists**: the smooth chart alone (`nN = nT = nC = 0`), with the chart
`CT` of `p1t1_exists_chart` for the weights, the chain chart of `p1corner_exists_chart`, an atlas
of `twoSpheres` of `p1n_exists_atlas` and an atlas of `sphere3` with open cores
(`exists_atlas_openCores`). -/
theorem p1gData_nil : Nonempty (P1GData 0 0 0) := by
  obtain ⟨As, hAs, hcov⟩ := exists_atlas_openCores
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto As rfl
  obtain ⟨CT, hle, hT1, hE, -⟩ := p1t1_exists_chart
  obtain ⟨CC₀, hC1, hL, -⟩ := p1corner_exists_chart
  obtain ⟨A, hA, h1, hG, -, -, hσ⟩ := p1n_exists_atlas
  exact ⟨{
    As := As, hAs := hAs, hcov := hcov, GS := GS, δs := CT.δ, h0s := CT.h0,
    hmonos := CT.hmono, hδs := CT.hδ0, CT := CT, hle := hle, hE := hE, hT1 := hT1, A := A,
    hA := hA, hDN := p1n_dense hA CT.δ CT.h0 CT.hmono hG CT.hδ CT.hδ0, hG := hG, hσ := hσ, h1 := h1,
    cN := fun _ j => j.elim0, rN := fun _ j => j.elim0, hRN := fun _ j => j.elim0,
    hSN := fun _ j => j.elim0, lT := fun j => j.elim0, ΛT := fun j => j.elim0,
    hΛT := fun j => j.elim0, κT := fun j => j.elim0, cT := fun j => j.elim0,
    rT := fun j => j.elim0, ρT := fun j => j.elim0, hRT := fun j => j.elim0,
    hST := fun j => j.elim0, hΛo := fun j => j.elim0, hκT := fun j => j.elim0,
    hρT := fun j => j.elim0, CC₀ := CC₀, hC1 := hC1, hL := hL, κC := fun _ j => j.elim0,
    rC := fun _ j => j.elim0, hRC := fun _ j => j.elim0, hDC := fun _ j => j.elim0,
    hFNN := fun _ _ j => j.elim0, hFNT := fun _ j => j.elim0, hΛK := fun j => j.elim0,
    hFNC := fun _ j => j.elim0, hFCC := fun _ _ j => j.elim0 }⟩

/-- **The transition inputs hold for every family with the smooth chart alone.** -/
theorem p1g_transIn_nil (D : P1GData 0 0 0) : P1GTransIn D where
  tsm j := j.elim0
  csmOpen _ j := j.elim0
  csmFwd _ j := j.elim0
  csmInv _ j := j.elim0
  offNN _ j := j.elim0
  offNC _ j := j.elim0
  offTT j := j.elim0
  offTC j := j.elim0
  offCC _ j := j.elim0

/-- **The data of `memoir_theorem_1_12_p1_of_transitions` up to Theorem 3.22 exist**: a family of
charts with its transition inputs. -/
theorem p1g_exists_data_transIn : ∃ D : P1GData 0 0 0, Nonempty (P1GTransIn D) :=
  let ⟨D⟩ := p1gData_nil
  ⟨D, ⟨p1g_transIn_nil D⟩⟩

end Witness

end GWMemoir
