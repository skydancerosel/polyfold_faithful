import GWMemoir.P1Fin9
import GWMemoir.P1Jc7

/-!
# Theorem 1.12 from local families of solutions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])`; read through the 2021 book, Definition 9.3.5 (p. 426), Theorem 9.5.4 (p. 438),
Theorem 15.4.1 and Definition 15.4.2 (pp. 701–702).

The solutions with three distinct marked images form one family over `Conf₃`.  In a model with many
charts the family need not lift to a continuous family of objects; it lifts near every point.

* **`p1hq_integral_of_lifts`**: the integral of `ev^*τ_D` over the solution set is `mass D`, when
  the family `y ↦ |obj y|` of classes is continuous and has a lift with positive graph charts near
  every `y₀`;
* `P1hqLifts`: the lifts for the Cauchy–Riemann functor in a model, with the orientation carried
  from the smooth chart;
* **`p1hq_inv_of_lifts`**: Theorem 1.12 for all smooth `2`-forms (`P1jcInv`) from the lifts,
  compactness of the solution set, transversality and general position.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open Polyfold.EpGroupoid MPolyfold StrongRetr

/-! ## 1. The integral -/

section Rep

variable {Y Z : Type 1} [TopologicalSpace Y] [TopologicalSpace Z] {pr : Y → Z}
  (S : StrongPolyfoldBundleStructure pr) {c : PolyfoldClass Z}
  (hS : (⟦S.toPolyfoldStructure⟧ : PolyfoldClass Z) = c)
  {f : S.toPolyfoldStructure.X.Obj → ULift.{1} (Fin 3 → S2)}
  (hf : S.toPolyfoldStructure.X.X.PObj.IsScSmoothMap (powMPolyfold E2 S2 3) f)
  (hinv : ∀ φ : S.toPolyfoldStructure.X.Mor,
    f (S.toPolyfoldStructure.X.X.src φ) = f (S.toPolyfoldStructure.X.X.tgt φ))
  {Gm : Z → ULift.{1} (Fin 3 → S2)}
  (hGm : ∀ x, Gm (S.toPolyfoldStructure.β (S.toPolyfoldStructure.X.X.π x)) = f x)
  {fS : S.A.Obj → S.A.W}

/-- **`∫_{(Λ₀ ∘ f, T̂)} ev^*τ_D = mass D` from local lifts** (Theorem 9.5.4): as
`p1_integral_of_obj_pos`, for a family of solutions `obj` whose classes depend continuously on the
point of `Conf₃`, and which near every `y₀` has the same classes as a family `l` with the reading
`P1SmChartAtPos` of the sheet in the model. -/
theorem p1hq_integral_of_lifts (P : OrientedRegularPerturbation S.A fS 5)
    (hΛ : P.Λ = zeroMultisection S.A) (hfF : S.A.B.IsScFredholmSection fS)
    (hsec : S.A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ S.A.X.PObj.smoothSet), Orx fS hfF y hy)
    (hcan : ∀ x ∈ EpGroupoid.supp (fun z => (P.Λ (fS z) : ℚ)),
      ∃ (K : KernelBranching S.A fS P.Λ x) (hc : K.FramesContinuous hfF hsec o)
        (hn : ∀ i, K.dim i = 5 + 1), (K.toOrientedTame hc hn).Represents P.T)
    {Z₀ : Set S.A.Obj} (hΘ : (fun z => (P.Λ (fS z) : ℚ)) = Z₀.indicator 1)
    (obj : (Fin 3 → E2) → S.A.Obj)
    (hZ : ∀ y, Injective y → obj y ∈ Z₀)
    (hev : ∀ y, Injective y → (f (obj y)).down = fun i => t4fChi.symm (y i))
    (hc : ContinuousOn (fun y => S.A.X.π (obj y)) {y | Injective y})
    (hloc : ∀ y₀, Injective y₀ → ∀ ε > 0, ∃ r, 0 < r ∧ r ≤ ε ∧
      ∃ (l : (Fin 3 → E2) → S.A.Obj) (W₀ : Set S.A.Obj),
        IsOpen W₀ ∧ l y₀ ∈ W₀ ∧ l y₀ ∈ Z₀ ∧ Nat.card (S.A.X.Isotropy (l y₀)) = 1 ∧
        (∀ p ∈ Metric.ball y₀ r, Injective p → S.A.X.π (l p) = S.A.X.π (obj p)) ∧
        (∀ y ∈ Z₀ ∩ W₀, ∃ p ∈ Metric.ball y₀ r, l p = y) ∧
        P1SmChartAtPos S hf fS hfF hsec o P.Λ Z₀ l y₀ r W₀)
    (hcov : ∀ x ∈ Z₀, Injective (f x).down → (∀ i, (f x).down i ∈ t4fChi.source) →
      ∃ y, Injective y ∧ S.A.X.π (obj y) = S.A.X.π x)
    (D : P1DiscData) :
    P.integral (p1W S hS hf hinv hGm D) = D.mass := by
  have hcΩ : ContinuousOn (fun y => S.A.X.π (obj y)) (p1Omega D) :=
    hc.mono fun y hy => p1Omega_injective D hy
  have hval : ∀ {y}, y ∈ p1Omega D → (p1Phi S hΘ obj hZ D y).1 = S.A.X.π (obj y) :=
    fun hy => p1Phi_val S hΘ obj hZ D hy
  have hinj : ∀ p q, Injective p → Injective q → S.A.X.π (obj p) = S.A.X.π (obj q) → p = q := by
    intro p q hp hq h
    have e' := congrArg ULift.down (p1_f_eq_of_pi_eq S hGm h)
    rw [hev p hp, hev q hq] at e'
    funext i
    exact t4fChi_symm_injective (congrFun e' i)
  refine p1_integral_rep_pos S hS hf hinv hGm P D (p1Phi S hΘ obj hZ D)
    (measurable_p1Phi S hΘ obj hZ D hcΩ) ?_ ?_ ?_ ?_
  · intro p hp q hq h
    have h' := congrArg Subtype.val h
    rw [hval hp, hval hq] at h'
    exact hinj p q (p1Omega_injective D hp) (p1Omega_injective D hq) h'
  · intro y hy
    rw [hval hy]
    have e := hGm (obj y)
    change Gm (S.γ (S.A.X.π (obj y))) = f (obj y) at e
    rw [e, hev y (p1Omega_injective D hy)]
  · rintro ⟨s, x, hx, rfl⟩ hs
    rw [p1_supp_eq S hΘ] at hx
    have e := hGm x
    change Gm (S.γ (S.A.X.π x)) = f x at e
    change (Gm (S.γ (S.A.X.π x))).down ∈ univ.pi D.disc at hs
    rw [e] at hs
    have hsrc : ∀ i, (f x).down i ∈ t4fChi.source := fun i => by
      obtain ⟨a, -, ha⟩ := hs i (mem_univ i)
      rw [← ha]; exact t4fChi_symm_mem_source a
    obtain ⟨y, hy, hyx⟩ := hcov x hx (p1_injective_of_mem_disc D hs) hsrc
    have hfy : (f (obj y)).down = (f x).down := congrArg ULift.down (p1_f_eq_of_pi_eq S hGm hyx)
    rw [hev y hy] at hfy
    have hyΩ : y ∈ p1Omega D :=
      pi_closedBall_subset_p1Omega D (p1_mem_closedBall_of_mem_disc D (hfy ▸ hs))
    exact ⟨y, hyΩ, Subtype.ext ((hval hyΩ).trans hyx)⟩
  · intro y₀ hy₀
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 (isOpen_p1Omega D) y₀ hy₀
    obtain ⟨r, hr0, hrε, l, W₀, hW₀, hxW₀, hxZ, hiso, hπ, hNb, hchart⟩ :=
      hloc y₀ (p1Omega_injective D hy₀) ε₀ hε₀
    have hrΩ : Metric.ball y₀ r ⊆ p1Omega D := (Metric.ball_subset_ball hrε).trans hball
    have hπ' : ∀ p ∈ Metric.ball y₀ r, S.A.X.π (l p) = S.A.X.π (obj p) := fun p hp =>
      hπ p hp (p1Omega_injective D (hrΩ hp))
    refine p1_locAt_rep_pos S hS hf hinv hGm P (p1Phi S hΘ obj hZ D) (p1Omega D) y₀ hΛ hfF hsec o
      hcan hΘ l hxZ hiso hr0 (fun p hp => (hval (hrΩ hp)).trans (hπ' p hp).symm) hrΩ hW₀ hxW₀ hNb
      ?_ (fun p hp => ?_) hchart
    · intro p hp p' hp' h
      rw [hπ' p hp, hπ' p' hp'] at h
      rw [hinj p p' (p1Omega_injective D (hrΩ hp)) (p1Omega_injective D (hrΩ hp')) h]
    · exact (congrArg ULift.down (p1_f_eq_of_pi_eq S hGm (hπ' p hp))).trans
        (hev p (p1Omega_injective D (hrΩ hp)))

end Rep

/-! ## 2. The Cauchy–Riemann section -/

section GW

open Polyfold.GroupoidalCategory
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
variable {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (GS : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {rs : ℝ} (hrs : 0 < rs)
  (hrR : rs ≤ p1SmRad hAs δs h0s hmonos) (ds : ℝ) (hδs : 0 < δs 0) (hrS : rs ≤ s2RegRad As)

/-- **The solutions of a model as a family over `Conf₃` with local lifts.**  `obj y`, for a triple
`y` of distinct points, is a solution with `ev(obj y) = χ̂⁻¹ ∘ y`; the classes `|obj y|` depend
continuously on `y`; every solution with three distinct marked images in the domain of `χ̂` has one
of these classes; and near every `y₀` there is a family `l` of objects with the classes of `obj`,
which gives all solutions in an open `W₀`, with graph charts of the sheet (`P1SmChartAt`) and with
the orientation at `l(y₀)` carried from the smooth chart (`P1SmCarriedAt`). -/
structure P1hqLifts {Y Z : Type 1} [TopologicalSpace Y] [TopologicalSpace Z] {pr : Y → Z}
    (S : StrongPolyfoldBundleStructure pr)
    {f : S.toPolyfoldStructure.X.Obj → ULift.{1} (Fin 3 → S2)}
    (hf : S.toPolyfoldStructure.X.X.PObj.IsScSmoothMap (powMPolyfold E2 S2 3) f)
    (fS : S.A.Obj → S.A.W) (hfF : S.A.B.IsScFredholmSection fS)
    (hsec : S.A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ S.A.X.PObj.smoothSet), Orx fS hfF y hy)
    (obj : (Fin 3 → E2) → S.A.Obj) : Prop where
  zero : ∀ y, Injective y → fS (obj y) = fiberZero S.A.P (obj y)
  ev : ∀ y, Injective y → (f (obj y)).down = fun i => t4fChi.symm (y i)
  cont : ContinuousOn (fun y => S.A.X.π (obj y)) {y | Injective y}
  cover : ∀ x, fS x = fiberZero S.A.P x → Injective (f x).down →
    (∀ i, (f x).down i ∈ t4fChi.source) → ∃ y, Injective y ∧ S.A.X.π (obj y) = S.A.X.π x
  lift : ∀ y₀, Injective y₀ → ∀ ε > 0, ∃ r, 0 < r ∧ r ≤ ε ∧
    ∃ (l : (Fin 3 → E2) → S.A.Obj) (W₀ : Set S.A.Obj),
      IsOpen W₀ ∧ l y₀ ∈ W₀ ∧ fS (l y₀) = fiberZero S.A.P (l y₀) ∧
      Nat.card (S.A.X.Isotropy (l y₀)) = 1 ∧
      (∀ p ∈ Metric.ball y₀ r, Injective p → S.A.X.π (l p) = S.A.X.π (obj p)) ∧
      (∀ y ∈ {x | fS x = fiberZero S.A.P x} ∩ W₀, ∃ p ∈ Metric.ball y₀ r, l p = y) ∧
      P1SmChartAt S hf fS (zeroMultisection S.A) {x | fS x = fiberZero S.A.P x} l y₀ r W₀ ∧
      P1SmCarriedAt hAs GS δs h0s hmonos hrs hrR ds hδs hrS S f hfF hsec o (l y₀)

/-- `P1hqLifts` for a family `obj` and the orientation `w`, given as a family `o_x ∈ Or_x`. -/
def P1hqHas {Y Z : Type 1} [TopologicalSpace Y] [TopologicalSpace Z] {pr : Y → Z}
    (S : StrongPolyfoldBundleStructure pr)
    {f : S.toPolyfoldStructure.X.Obj → ULift.{1} (Fin 3 → S2)}
    (hf : S.toPolyfoldStructure.X.X.PObj.IsScSmoothMap (powMPolyfold E2 S2 3) f)
    (fS : S.A.Obj → S.A.W) {T : Type 1} (w : T) : Prop :=
  ∀ (hfF : S.A.B.IsScFredholmSection fS) (hsec : S.A.B.HasScPlusSectionsThrough)
    (o : ∀ y (hy : y ∈ S.A.X.PObj.smoothSet), Orx fS hfF y hy), HEq o w →
    ∃ obj, P1hqLifts hAs GS δs h0s hmonos hrs hrR ds hδs hrS S hf fS hfF hsec o obj

set_option maxHeartbeats 1000000 in -- the model of the orientation
/-- **The sheet formula at `mass D` from local lifts**: for every control pair the unperturbed
solution set with the inherited orientation integrates `ev^*τ_D` to `mass D`. -/
theorem p1hq_sheet_of_lifts (D : P1DiscData) (h : CRProps Fb h339 ιV hd c)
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
    (hl : P1hqHas hAs GS δs h0s hmonos hrs hrR ds hδs hrS (gwStructure hTF hLF Fb h339 c)
      (p1EvF_isScSmoothMap hTF hLF Fb h339 L c hev) (dbarFunctor Fb h339 ιV hd c) o.o) :
    P1Sheet h o (gwEv hev c) D D.mass := by
  cases o with
  | mk a ha' hF hsec t hot oo hoo =>
  dsimp only at ho
  subst ho
  obtain ⟨obj, hq⟩ := hl hF.2 hsec oo HEq.rfl
  set o : OrientationRep (dbarSection hTF hLF Fb h339 ιV hd c h) :=
    ⟨_, ha', hF, hsec, t, hot, oo, hoo⟩ with hodef
  have HI : CanonicalInput_all o (5 + 1) :=
    ⟨(memoir_theorem_1_11 hTF hLF Fb h339 ιV hd c h).1, hidx⟩
  intro n U' hcc
  have hint := p1hq_integral_of_lifts
    (gwStructure hTF hLF Fb h339 c) (toPolyfoldStructure_mem o.a.hS)
    (p1EvF_isScSmoothMap hTF hLF Fb h339 L c hev)
    (p1EvF_inv hTF hLF Fb h339 L c) (Gm := evOrbit L)
    (fun _ => rfl) (trivialPerturbation hbump hbd hcc.1 hcc.2.1 hcc o HI htr) rfl hF.2 hsec oo
    (trivialPerturbation_isCanonical hbump hbd hcc.1 hcc.2.1 hcc o HI htr).2
    (t4zl_theta_indicator hF.1.1.1) obj hq.zero hq.ev hq.cont (fun y₀ hy₀ ε hε => ?_) hq.cover D
  · exact ⟨trivialSolutionSet hbump hbd hcc.1 hcc.2.1 hcc o HI htr,
      trivialSolutionSet_isAdmissible _ _ _ _ _ _ _ _ hgp,
      trivialSolutionSet_isInheritedFrom _ _ _ _ _ _ _ _,
      (trivialSolutionSet_integral_eq _ _ _ _ _ _ _ _ _).trans hint⟩
  · obtain ⟨r, hr0, hrε, l, W₀, hW, hxW, hxZ, hiso, hπ, hN, hch, hcar⟩ := hq.lift y₀ hy₀ ε hε
    refine ⟨r, hr0, hrε, l, W₀, hW, hxW, hxZ, hiso, hπ, hN, ?_⟩
    refine p1_smChartAtPos_of_carried hAs GS δs h0s hmonos hrs hrR ds hδs hrS _ _ hF.2 hsec oo hr0
      hxZ hch (fun i => ?_) hcar
    have e := p1_f_eq_of_pi_eq (gwStructure hTF hLF Fb h339 c) (f := p1EvF hTF hLF Fb h339 L c)
      (Gm := evOrbit L) (fun _ => rfl) (hπ y₀ (Metric.mem_ball_self hr0) hy₀)
    rw [e, hq.ev y₀ hy₀]
    exact t4fChi_symm_mem_source _

/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])` from local lifts**: with `∂Z = ∅`, bump
functions, index `6`, sc-smooth evaluations, compact solution set, transversality and general
position of the unperturbed section, the lifts `P1hqLifts` give the invariant
`∫α₁ · ∫α₂ · ∫α₃` for every control pair, every admissible perturbation and all smooth
`2`-forms. -/
theorem p1hq_inv_of_lifts (h : CRProps Fb h339 ιV hd c)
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
    (hl : P1hqHas hAs GS δs h0s hmonos hrs hrR ds hδs hrS (gwStructure hTF hLF Fb h339 c)
      (p1EvF_isScSmoothMap hTF hLF Fb h339 L c hev) (dbarFunctor Fb h339 ιV hd c) o.o) :
    P1jcInv (dbarSection hTF hLF Fb h339 ιV hd c h) o (gwEv hev c) := by
  have hv : ∀ D : P1DiscData, P1Value h o (gwEv hev c) D 1 := fun D => by
    have hs := p1hq_sheet_of_lifts hAs GS δs h0s hmonos hrs hrR ds hδs hrS D h hbump hbd o ho hidx
      hev htr hgp hl
    rw [D.mass_eq_one] at hs
    exact p1Value_of_sheet D h hbump hbd hcs o ho hidx _ hs
  obtain ⟨h1, h2, h3⟩ := p1fb_value_all h hbump hbd o ho hidx (gwEv hev c) htr hgp hv
  exact P1jcInv.of_disc hbd h1 hidx h2 h3

end GW

end GWMemoir
