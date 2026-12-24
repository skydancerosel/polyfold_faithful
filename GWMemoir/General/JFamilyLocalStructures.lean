import Polyfold.Chapter15.AdmissibleCobordism

/-!
# Local dependence of the solution sets and of their orientations on the section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, the paragraph after Remark 1.13; HWZ, *Polyfold and
Fredholm Theory*, §§15.2–15.4.

Let `f`, `g` be two sections of a strong bundle over an ep-groupoid and `Λ`, `Λ'` two sc⁺-multisections, and suppose that
`f = g` on an open set `V` and `Λ = Λ'` over `V`.  Then the linearizations, the local branching structures of `Λ ∘ f` and
`Λ' ∘ g`, and the orientations of the sheets agree over `V`.

## Main results

* `subDeriv_eq_of_eqOn`, `isReducedOntoAtPt_iff_of_eqOn`: the linearizations over `V`;
* **`transferKernelBranching`**: a local branching structure on `U ⊆ V` for `(f, Λ)` is one for `(g, Λ')`;
* `OrientationsAgreeOn`: two orientations of `f` and `g` which agree over `V`;
* **`transferKernelBranching_orTangent`**: then the oriented sheets are the same.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter Module

noncomputable section

namespace GWMemoir.General

open Polyfold Polyfold.SBLocalization Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold
  Polyfold.Linearization15 Polyfold.EpGroupoid

universe u

variable {A : SEP.{u}} {f g : A.Obj → A.W} {Λ Λ' : A.W → ℚ≥0} {V : Set A.Obj}

/-! ## 1. The linearizations -/

lemma principal_eq_of_eqOn (hfg : EqOn f g V) (c : StrongBundleChart A.X.PObj A.P) (hc : c.φ.source ⊆ V) :
    ∀ z ∈ c.U, c.principal f (r c.R z) = c.principal g (r c.R z) := fun z hz => by
  have h : c.φ.symm (r c.R z) ∈ c.φ.source := c.φ.symm_mapsTo (c.r_mem_O hz)
  simp only [StrongBundleChart.principal, hfg (hc h)]

/-- **`(f - s)'(y) = (g - s)'(y)`** in a chart with domain in `V`. -/
theorem subDeriv_eq_of_eqOn (hf : A.B.IsScSmoothSection f) (hfg : EqOn f g V) {s : A.Obj → A.W} {O : Set A.Obj}
    (hs : IsScPlusSectionOn A s O) {c : StrongBundleChart A.X.PObj A.P} (hc : A.B.IsChart c) (hcO : c.φ.source ⊆ O)
    (hcV : c.φ.source ⊆ V) {z : c.φ.model.E 1} (hz : c.φ.model.E.toBase 1 z ∈ c.U) :
    subDeriv c f s z = subDeriv c g s z :=
  (scDeriv_congr (f' := (fun y => c.principal g y - c.principal s y) ∘ r c.R) c.relOpen.isScDomain
    (isSc1_sub_comp_r hf hs hc hcO)
    (fun y hy => by simp only [comp_apply, principal_eq_of_eqOn hfg c hcV y hy]) hz).symm

lemma toBase_mem_U {c : StrongBundleChart A.X.PObj A.P} {y : A.Obj} (hy : y ∈ c.φ.source) {z : c.φ.model.E 1}
    (hz : c.φ.model.E.toBase 1 z = c.φ y) : c.φ.model.E.toBase 1 z ∈ c.U := by
  rw [hz]
  exact mem_U_of_mem_O c.isRetraction (by rw [c.r_image]; exact c.φ.mapsTo_model y hy)

/-- The local representations agree over `V`. -/
lemma isLocalRepOn_of_eqOn (hΛ : ∀ w, A.P w ∈ V → Λ w = Λ' w) (hV : IsOpen V) {O : Set A.Obj} (hO : IsOpen O) {k : ℕ}
    {s : Fin k → A.Obj → A.W} {σ : Fin k → ℚ≥0} (h : IsLocalRepOn A Λ O s σ) : IsLocalRepOn A Λ' (O ∩ V) s σ := by
  have h' := h.mono (hO.inter hV) inter_subset_left
  exact ⟨h'.1, h'.2.1, h'.2.2.1, fun w hw => by rw [← hΛ w hw.2]; exact h'.2.2.2 w hw⟩

/-- **The operators of `T(f, Λ)(x)` and `T(g, Λ')(x)` agree for `x ∈ V`.** -/
theorem mem_support_linearization_iff_of_eqOn (hf : A.E.IsScFredholmSectionFunctor f)
    (hg : A.E.IsScFredholmSectionFunctor g) (hΛm : IsScPlusMultisection A Λ) (hV : IsOpen V) (hfg : EqOn f g V)
    (hΛ : ∀ w, A.P w ∈ V → Λ w = Λ' w) {x : A.X.PObj.Level 1} (hx : A.X.PObj.levelVal 1 x ∈ V)
    (L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}) :
    L ∈ (linearization f Λ x).support ↔ L ∈ (linearization g Λ' x).support := by
  obtain ⟨d⟩ := nonempty_localLinData hΛm x
  have ho : IsOpen (d.c.φ.source ∩ V) := d.c.φ.isOpen_source.inter hV
  set c := d.c.restrict inter_subset_left ho
  have hc : A.B.IsChart c := d.isChart.restrict inter_subset_left ho
  have hxc : A.X.PObj.levelVal 1 x ∈ c.φ.source := ⟨d.mem, hx⟩
  have hcO : c.φ.source ⊆ d.O := fun y hy => d.sub hy.1
  have hcV : c.φ.source ⊆ V := fun y hy => hy.2
  have hrep := isLocalRepOn_of_eqOn hΛ hV d.isOpen d.rep
  rw [linearization_eq hf ⟨d.O, d.isOpen, d.k, d.s, d.σ, d.rep, c, hc, hcO, hxc⟩,
    linearization_eq hg ⟨d.O ∩ V, d.isOpen.inter hV, d.k, d.s, d.σ, hrep, c, hc, fun y hy => ⟨hcO hy, hcV hy⟩, hxc⟩]
  refine (mem_support_linSumIntr_iff hf.1.1.1 d.rep.1 (fun i => (d.rep.2.1 i).1) hcO hxc L).trans
    (Iff.trans ?_ (mem_support_linSumIntr_iff hg.1.1.1 hrep.1 (fun i => (hrep.2.1 i).1)
      (fun y hy => ⟨hcO hy, hcV hy⟩) hxc L).symm)
  refine exists_congr fun i => ?_
  rw [hfg hx, subDeriv_eq_of_eqOn hf.1.1 hfg (d.rep.2.1 i) hc hcO hcV
    (toBase_mem_U hxc (A.X.PObj.toBase_levelLift c.isChart hxc (levelVal_mem x)))]

/-- **General position at a point of `V`** is the same for `(f, Λ)` and `(g, Λ')`. -/
theorem isReducedOntoAtPt_iff_of_eqOn (hf : A.E.IsScFredholmSectionFunctor f)
    (hg : A.E.IsScFredholmSectionFunctor g) (hΛm : IsScPlusMultisection A Λ) (hV : IsOpen V) (hfg : EqOn f g V)
    (hΛ : ∀ w, A.P w ∈ V → Λ w = Λ' w) {x : A.X.PObj.Level 1} (hx : A.X.PObj.levelVal 1 x ∈ V) :
    IsReducedOntoAtPt f Λ x ↔ IsReducedOntoAtPt g Λ' x := by
  unfold IsReducedOntoAtPt
  exact forall_congr' fun L => by rw [mem_support_linearization_iff_of_eqOn hf hg hΛm hV hfg hΛ hx L]

/-! ## 2. The local branching structures -/

/-- **A local branching structure described by kernels for `(f, Λ)` on `U ⊆ V` is one for `(g, Λ')`**, with the same sheets,
weights and sections. -/
def transferKernelBranching (hf : A.B.IsScSmoothSection f) (hV : IsOpen V) (hfg : EqOn f g V)
    (hΛ : ∀ w, A.P w ∈ V → Λ w = Λ' w) (hP : IsSection A.P f) {x : A.Obj} (K : KernelBranching A f Λ x)
    (hU : K.U ⊆ V) : KernelBranching A g Λ' x where
  U := K.U
  isOpen_U := K.isOpen_U
  mem_U := K.mem_U
  ι := K.ι
  fintype := K.fintype
  M := K.M
  subset_U := K.subset_U
  isSmoothSubmanifold := K.isSmoothSubmanifold
  mem_M := K.mem_M
  isProperMap := K.isProperMap
  σ := K.σ
  σ_pos := K.σ_pos
  eq_sum y hy := by
    rw [← K.eq_sum y hy, ← hfg (hU hy), hΛ (f y) (by rw [hP y]; exact hU hy)]
  rep := K.rep
  U_eq := K.U_eq
  hasPropernessProperty := K.hasPropernessProperty
  hasTameInducedStructure := K.hasTameInducedStructure
  dim := K.dim
  isSubmanifoldOfDim := K.isSubmanifoldOfDim
  O := K.O ∩ V
  isOpen_O := K.isOpen_O.inter hV
  U_subset y hy := ⟨K.U_subset hy, hU hy⟩
  k := K.k
  sAll := K.sAll
  σAll := K.σAll
  isLocalRep := isLocalRepOn_of_eqOn hΛ hV K.isOpen_O K.isLocalRep
  idx := K.idx
  idx_injective := K.idx_injective
  σ_eq := K.σ_eq
  mem_range j z hz h := K.mem_range j z hz (by rw [hfg (hU hz)]; exact h)
  M_eq i := by
    rw [K.M_eq i]
    ext z
    exact ⟨fun h => ⟨h.1, by rw [← hfg (hU h.1)]; exact h.2⟩, fun h => ⟨h.1, by rw [hfg (hU h.1)]; exact h.2⟩⟩
  smooth := K.smooth
  tangent_eq i y hy c hc hsub hyc z hz := by
    rw [K.tangent_eq i y hy c hc (hsub.trans inter_subset_left) hyc z hz]
    simp only [kerSet, subDeriv_eq_of_eqOn hf hfg (K.isLocalRep.2.1 (K.idx i)) hc (hsub.trans inter_subset_left)
      (hsub.trans inter_subset_right) (toBase_mem_U hyc hz)]
  onto i y hy c hc hsub hyc z hz := by
    rw [← subDeriv_eq_of_eqOn hf hfg (K.isLocalRep.2.1 (K.idx i)) hc (hsub.trans inter_subset_left)
      (hsub.trans inter_subset_right) (toBase_mem_U hyc hz)]
    exact K.onto i y hy c hc (hsub.trans inter_subset_left) hyc z hz

/-! ## 3. The orientations -/

/-- **Two orientations `o` of `f` and `o'` of `g` agree over `V`**: for every smooth `y ∈ V`, read in the charts with domain in
`V`, they have the same value at every operator which belongs to `Lin(f, y)` and to `Lin(g, y)`. -/
def OrientationsAgreeOn (V : Set A.Obj) (hf : A.B.IsScFredholmSection f) (hg : A.B.IsScFredholmSection g)
    (o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hf y hy)
    (o' : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx g hg y hy) : Prop :=
  ∀ y (hys : y ∈ A.X.PObj.smoothSet) (c : StrongBundleChart A.X.PObj A.P) (hc : A.B.IsChart c)
    (hyc : y ∈ c.φ.source), c.φ.source ⊆ V →
    ∀ L (h : L ∈ (chartPtOf c hc hyc hys).linSet f) (h' : L ∈ (chartPtOf c hc hyc hys).linSet g),
      (toChartOr hf hys c hc hyc (o y hys)) ⟨L, h⟩ = (toChartOr hg hys c hc hyc (o' y hys)) ⟨L, h'⟩

/-- The orientation of the kernel depends only on the orientation of the operator. -/
lemma orKerOrientation_congr {y : A.Obj} (hf : A.B.IsScFredholmSection f) (hg : A.B.IsScFredholmSection g)
    (p : ChartPoint A.B y) (o : p.Or f hf) (o' : p.Or g hg) {L : ↥p.T →L[ℝ] ↥p.K} (hL : L ∈ p.linSet f)
    (hL' : L ∈ p.linSet g) (h : o ⟨L, hL⟩ = o' ⟨L, hL'⟩) (hs : Surjective L) {N : Submodule ℝ (p.c.φ.model.E 0)}
    (hN : (LinearMap.ker (L : ↥p.T →ₗ[ℝ] ↥p.K)).map (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0) = N)
    [FiniteDimensional ℝ N] {k : ℕ} (hk : finrank ℝ N = k) :
    p.orKerOrientation o hL hs hN hk = p.orKerOrientation o' hL' hs hN hk :=
  congrArg (fun ρ => pullOr hk (LinearEquiv.refl ℝ N) (surjRay hs p.T.subtypeL Subtype.val_injective hN ρ)) h

/-- The oriented kernel depends only on the operator and on its orientation. -/
lemma linOrTangent_congr {y : A.Obj} (hf : A.B.IsScFredholmSection f) (hg : A.B.IsScFredholmSection g)
    (p : ChartPoint A.B y) (o : p.Or f hf) (o' : p.Or g hg) {L L' : ↥p.T →L[ℝ] ↥p.K} (hL : L ∈ p.linSet f)
    (hL' : L' ∈ p.linSet g) (e : L = L') (h : ∀ h' : L ∈ p.linSet g, o ⟨L, hL⟩ = o' ⟨L, h'⟩) :
    linOrTangent hf p o ⟨L, hL⟩ = linOrTangent hg p o' ⟨L', hL'⟩ := by
  subst e
  by_cases hs : Surjective (L : ↥p.T →L[ℝ] ↥p.K)
  · have hfin := p.finiteDimensional_of_mem_linSet hf hL rfl
    unfold linOrTangent
    rw [dif_pos hs, dif_pos hs, orKerOrientation_congr hf hg p o o' hL hL' (h hL') hs rfl rfl]
  · unfold linOrTangent
    rw [dif_neg hs, dif_neg hs]

/-- **The oriented sheets of the two structures agree**: `(T_yMᵢ, o_{i,y}) = (T_yMᵢ, o'_{i,y})`. -/
theorem transferKernelBranching_orTangent (hf : A.B.IsScFredholmSection f) (hg : A.B.IsScFredholmSection g)
    (hV : IsOpen V) (hfg : EqOn f g V) (hΛ : ∀ w, A.P w ∈ V → Λ w = Λ' w) (hP : IsSection A.P f)
    (hsec : A.B.HasScPlusSectionsThrough) {o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hf y hy}
    {o' : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx g hg y hy} (ho : OrientationsAgreeOn V hf hg o o') {x : A.Obj}
    (K : KernelBranching A f Λ x) (hU : K.U ⊆ V) (i : K.ι) {y : A.Obj} (hy : y ∈ K.M i) :
    K.orTangent hf hsec o i y =
      (transferKernelBranching hf.isScSmooth hV hfg hΛ hP K hU).orTangent hg hsec o' i y := by
  set K' := transferKernelBranching hf.isScSmooth hV hfg hΛ hP K hU with hK'
  have hy' : y ∈ K'.M i := hy
  have hys := K.smooth i y hy
  have hyO : y ∈ K'.O := K'.mem_O hy'
  have hc := K'.isChart_chart y
  have hyc := K'.mem_chart hyO
  have hsub := K'.chart_subset y
  have e1 := K.orTangent_eq_linOrTangent hf hsec o hy hc hyc (hsub.trans inter_subset_left) hys (K.eq_of_mem hy)
  have e2 := K'.orTangent_eq_linOrTangent hg hsec o' hy' hc hyc hsub hys (K'.eq_of_mem hy')
  rw [e1, e2]
  refine linOrTangent_congr hf hg _ _ _ _ _ (ContinuousLinearMap.ext fun v => Subtype.ext ?_) fun h' =>
    ho y hys _ hc hyc (hsub.trans inter_subset_right) _ _ h'
  have hz := (chartPtOf (K'.chart y) hc hyc hys).toBase_z
  exact congrArg (fun M : _ →L[ℝ] _ => M v.1) (subDeriv_eq_of_eqOn hf.isScSmooth hfg (K.isScPlus i) hc
    (hsub.trans inter_subset_left) (hsub.trans inter_subset_right) (toBase_mem_U hyc hz))

end GWMemoir.General
