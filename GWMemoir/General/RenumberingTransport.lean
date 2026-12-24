import GWMemoir.General.Theorem112Classes

/-!
# Transport of a strong polyfold bundle along homeomorphisms

H. Hofer, K. Wysocki, E. Zehnder, *Polyfold and Fredholm Theory*, Definitions 16.3.1, 16.3.3, 16.3.18, 16.6.5, Theorem 16.6.6;
*Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.4, Theorem 1.12 (super-symmetry).

Let `p : Y → Z`, `p' : Y' → Z'` be maps and `Φ : Y → Y'`, `φ : Z → Z'` homeomorphisms with `p' ∘ Φ = φ ∘ p`.  A strong polyfold
bundle structure `((P : W → X, μ), Γ, γ)` for `p` gives the structure `((P : W → X, μ), Φ ∘ Γ, φ ∘ γ)` for `p'`, with the same
strong bundle over the same ep-groupoid.  Sections, orientations, perturbations and forms are therefore carried over without a
change of their representatives.

## Main definitions and results

* `BundleHomeo p p'`: the pair `(Φ, φ)`; `BundleHomeo.structureMap`, **`BundleHomeo.bundleMap`**: the transport of structures and
  of strong polyfold bundles.
* `BundleHomeo.sectionRepMap`, `BundleHomeo.IsSectionMap`, **`BundleHomeo.orientationMap`**: sections and orientations.
* `BundleHomeo.controlsCompactness_map`: pairs controlling compactness.
* `BundleHomeo.IsFormMap`, `BundleHomeo.IsMapOver`: corresponding forms on `Z` and `Z'`, corresponding maps `Z → W` and `Z' → W`;
  `BundleHomeo.IsMapOver.isFormMap`: the pull-backs by corresponding maps correspond.
* **`BundleHomeo.exists_admissiblePerturbation_map_pullback`**, **`BundleHomeo.exists_admissiblePointPerturbation_map_pullback`**:
  an admissible perturbation of a section is carried to an admissible perturbation of the corresponding section with the
  corresponding orientation, and the integrals (for index `0` the counts) of pull-backs by corresponding maps agree.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open Polyfold Polyfold.EPLocalization Polyfold.EPLocalization.EPLoc Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
  Polyfold.SBLocalization Polyfold.StrongPolyfoldBundleStructure

noncomputable section

namespace GWMemoir.General

universe u

variable {Y Z Y' Z' : Type u} [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace Y'] [TopologicalSpace Z']
  {p : Y → Z} {p' : Y' → Z'}

/-! ## 1. Bundles -/

/-- **An isomorphism of the maps `p : Y → Z` and `p' : Y' → Z'`** by homeomorphisms. -/
structure BundleHomeo (p : Y → Z) (p' : Y' → Z') where
  /-- the homeomorphism of the total spaces -/
  total : Y ≃ₜ Y'
  /-- the homeomorphism of the bases -/
  base : Z ≃ₜ Z'
  comm : ∀ y, p' (total y) = base (p y)

namespace BundleHomeo

variable (h : BundleHomeo p p')

/-- The structure `((P : W → X, μ), Φ ∘ Γ, φ ∘ γ)`. -/
def structureMap (S : StrongPolyfoldBundleStructure p) : StrongPolyfoldBundleStructure p' where
  A := S.A
  isZhou := S.isZhou
  paracompact := S.paracompact
  isLRLocal := S.isLRLocal
  Γ := S.Γ.trans h.total
  γ := S.γ.trans h.base
  comm := funext fun q => (h.comm _).trans (congrArg h.base (S.p_Γ q))

theorem structureMap_equiv {S S' : StrongPolyfoldBundleStructure p} (e : Equiv S S') :
    Equiv (h.structureMap S) (h.structureMap S') := by
  obtain ⟨F, hF, h1, h2⟩ := e
  exact ⟨F, hF, funext fun q => congrArg h.base (congrFun h1 q), funext fun q => congrArg h.total (congrFun h2 q)⟩

/-- **The strong polyfold bundle on `p'`** transported from one on `p`. -/
def bundleMap (c : StrongPolyfoldBundle p) : StrongPolyfoldBundle p' :=
  Quotient.map h.structureMap (fun _ _ e => h.structureMap_equiv e) c

@[simp] theorem bundleMap_mk (S : StrongPolyfoldBundleStructure p) : h.bundleMap ⟦S⟧ = ⟦h.structureMap S⟧ := rfl

variable {h} {c : StrongPolyfoldBundle p} {c' : StrongPolyfoldBundle p'}

theorem mk_structureMap (hc : h.bundleMap c = c') {S : StrongPolyfoldBundleStructure p} (hS : ⟦S⟧ = c) :
    ⟦h.structureMap S⟧ = c' := by
  rw [← hc, ← hS]; rfl

/-! ## 2. Sections -/

/-- The representative `(Φ ∘ f ∘ φ⁻¹, F)` of a section. -/
def sectionRepMap (hc : h.bundleMap c = c') (a : SectionRep c) : SectionRep c' where
  S := h.structureMap a.S
  hS := mk_structureMap hc a.hS
  F := a.F
  hF := a.hF
  f z := h.total (a.f (h.base.symm z))
  continuous_f := h.total.continuous.comp (a.continuous_f.comp h.base.symm.continuous)
  isSection z := by rw [h.comm, a.isSection, Homeomorph.apply_symm_apply]
  comm x := by
    change h.total (a.f (h.base.symm (h.base (a.S.γ (a.S.A.X.π x))))) = h.total (a.S.Γ _)
    rw [Homeomorph.symm_apply_apply]
    exact congrArg h.total (a.comm x)

/-- Sections of `p` and `p'` which correspond. -/
def IsSectionMap (h : BundleHomeo p p') (s : ScSection c) (s' : ScSection c') : Prop :=
  ∀ z, s'.toFun (h.base z) = h.total (s.toFun z)

theorem mk_sectionRepMap (hc : h.bundleMap c = c') {s : ScSection c} {s' : ScSection c'} (hs : IsSectionMap h s s')
    {a : SectionRep c} (ha : ⟦a⟧ = s) : ⟦sectionRepMap hc a⟧ = s' := by
  refine ScSection.ext_toFun (funext fun z => ?_)
  obtain ⟨z, rfl⟩ := h.base.surjective z
  rw [hs z, ← ha]
  exact congrArg (fun w => h.total (a.f w)) (h.base.symm_apply_apply z)

/-- **Transport of an orientation**: the same model and the same orientations. -/
def orientationMap (hc : h.bundleMap c = c') {s : FredholmSection c} {s' : FredholmSection c'}
    (hs : IsSectionMap h s.1 s'.1) (o : OrientationRep s) : OrientationRep s' where
  a := sectionRepMap hc o.a
  ha := mk_sectionRepMap hc hs o.ha
  hF := o.hF
  hsec := o.hsec
  t := o.t
  isOrientationTopology := o.isOrientationTopology
  o := o.o
  isOrientation := o.isOrientation

/-! ## 3. Control of compactness -/

variable (h) in
/-- The function `n ∘ Φ⁻¹`. -/
def normMap (n : Y → ℝ) : Y' → ℝ := fun y => n (h.total.symm y)

theorem normOf_structureMap (S : StrongPolyfoldBundleStructure p) (n : Y → ℝ) :
    (h.structureMap S).normOf (h.normMap n) = S.normOf n :=
  funext fun e => congrArg n (h.total.symm_apply_apply (S.oneToY e))

theorem isAuxNorm_normMap (hc : h.bundleMap c = c') {n : Y → ℝ} (hn : c.IsAuxNorm n) : c'.IsAuxNorm (h.normMap n) := by
  obtain ⟨S, hS⟩ := Quotient.exists_rep c
  refine definition_16_3_9.2 ⟨h.structureMap S, mk_structureMap hc hS, ?_⟩
  unfold StrongPolyfoldBundleStructure.IsAuxNormFor
  rw [normOf_structureMap]
  exact hn S hS

theorem controlsCompactness_map (hc : h.bundleMap c = c') {s : ScSection c} {s' : ScSection c'} (hs : IsSectionMap h s s')
    {n : Y → ℝ} {U : Set Z} (hn : s.ControlsCompactness n U) : s'.ControlsCompactness (h.normMap n) (h.base.symm ⁻¹' U) := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep s
  have ha := mk_sectionRepMap hc hs (a := a) rfl
  have hU := hn.2.1.preimage h.base.symm.continuous
  rw [← ha]
  refine (SectionRep.controlsCompactness_iff _ (isAuxNorm_normMap hc hn.1) hU).2 ?_
  have h1 := (a.controlsCompactness_iff hn.1 hn.2.1).1 hn
  have e : (sectionRepMap hc a).g ⁻¹' (h.base.symm ⁻¹' U) = a.g ⁻¹' U := by
    ext x
    exact iff_of_eq (congrArg (· ∈ U) (h.base.symm_apply_apply (a.g x)))
  rw [e]
  have e2 := normOf_structureMap (h := h) a.S n
  change SBLocalization.ControlsCompactness a.S.A a.F ((h.structureMap a.S).normOf (h.normMap n)) _
  rw [e2]; exact h1

theorem isControlledBy_map (hc : h.bundleMap c = c') {n : Y → ℝ} {U : Set Z} (S : StrongPolyfoldBundleStructure p)
    (hS : ⟦S⟧ = c) {Λ : S.A.W → ℚ≥0} (hΛ : IsScPlusMultisection S.A Λ)
    (ht : ScPlusMultisection.IsControlledBy (c := c) ⟦ofFunctor S hS Λ hΛ⟧ n U) :
    ScPlusMultisection.IsControlledBy (c := c')
      ⟦ofFunctor (h.structureMap S) (mk_structureMap hc hS) Λ hΛ⟧ (h.normMap n) (h.base.symm ⁻¹' U) := by
  constructor
  · intro z
    obtain ⟨x, rfl⟩ := (h.structureMap S).surjective_γπ z
    have e1 := normLam_eq (mk_structureMap hc hS) (h.normMap n) Λ
      (ofFunctor (h.structureMap S) (mk_structureMap hc hS) Λ hΛ).lam x
        fun w _ => (ofFunctor (h.structureMap S) (mk_structureMap hc hS) Λ hΛ).comm w
    have e2 := normLam_eq hS n Λ (ofFunctor S hS Λ hΛ).lam x
      fun w _ => (ofFunctor S hS Λ hΛ).comm w
    have e3 := ht.1 (S.γ (S.A.X.π x))
    refine e1.le.trans ?_
    rw [normOf_structureMap]
    exact e2.symm.le.trans e3
  · rw [← remark_16_5_3]
    have h2 := ht.2
    rw [← remark_16_5_3] at h2
    rintro _ ⟨q, hq, rfl⟩
    exact (congrArg (· ∈ U) (h.base.symm_apply_apply (S.γ q))).mpr (h2 ⟨q, hq, rfl⟩)

/-! ## 4. Forms and maps -/

/-- The polyfold structures of `S` and of its image have the same ep-groupoid. -/
theorem toPolyfoldStructure_map_mem (hc : h.bundleMap c = c') {S : StrongPolyfoldBundleStructure p} (hS : ⟦S⟧ = c) :
    (⟦(h.structureMap S).toPolyfoldStructure⟧ : PolyfoldClass Z') = c'.polyfold :=
  toPolyfoldStructure_mem (mk_structureMap hc hS)

/-- **The form `ω'` on `Z'` corresponds to `ω`** if they have the same representative in the model `S`. -/
def IsFormMap (hc : h.bundleMap c = c') {k : ℕ} (S : StrongPolyfoldBundleStructure p) (hS : ⟦S⟧ = c)
    (ω : ScForm c.polyfold k) (ω' : ScForm c'.polyfold k) : Prop :=
  ScForm.toStructure (h.structureMap S).toPolyfoldStructure (toPolyfoldStructure_map_mem hc hS) ω' =
    ScForm.toStructure S.toPolyfoldStructure (toPolyfoldStructure_mem hS) ω

private lemma toStructure_change {W : Type u} [TopologicalSpace W] {d : PolyfoldClass W} {k : ℕ} {q q' : PolyfoldStructure W}
    (hq : (⟦q⟧ : PolyfoldClass W) = d) (hq' : (⟦q'⟧ : PolyfoldClass W) = d) {f : EPLoc.of q.X ⟶ EPLoc.of q'.X}
    (hf : IsGeneralizedIso f) (hβ : ⇑q.β = ⇑q'.β ∘ orbitMap f) (ω : ScForm d k) :
    ScForm.toStructure q' hq' ω = formsPush f hf k (ScForm.toStructure q hq ω) := by
  conv_lhs => rw [← ScForm.mk_toStructure q hq ω]
  exact ScForm.toStructure_mk_of hq hq' _ hf hβ

/-- The correspondence of forms does not depend on the model. -/
theorem IsFormMap.of_structure {hc : h.bundleMap c = c'} {k : ℕ} {S S' : StrongPolyfoldBundleStructure p} {hS : ⟦S⟧ = c}
    (hS' : ⟦S'⟧ = c) {ω : ScForm c.polyfold k} {ω' : ScForm c'.polyfold k} (H : IsFormMap hc S hS ω ω') :
    IsFormMap hc S' hS' ω ω' := by
  obtain ⟨F, hF, hγ, -⟩ : Equiv S S' := Quotient.exact (hS.trans hS'.symm)
  have hb := (GenSBMap.remark_10_5_3 hF).1
  have e1 := toStructure_change (toPolyfoldStructure_mem hS) (toPolyfoldStructure_mem hS') hb hγ.symm ω
  have e2 := toStructure_change (toPolyfoldStructure_map_mem hc hS) (toPolyfoldStructure_map_mem hc hS') hb
    (funext fun q => congrArg h.base (congrFun hγ.symm q)) ω'
  unfold IsFormMap at H ⊢
  rw [e1, e2, ← H]; rfl

variable {W : Type u} [TopologicalSpace W] {d : PolyfoldClass W}

/-- **The map `e' : Z' → W` corresponds to `e : Z → W`** if they are represented by the same generalized map on a model. -/
def IsMapOver (hc : h.bundleMap c = c') (e : ScMap c.polyfold d) (e' : ScMap c'.polyfold d) : Prop :=
  ∃ (S : StrongPolyfoldBundleStructure p) (hS : ⟦S⟧ = c) (q : PolyfoldStructure W) (hq : (⟦q⟧ : PolyfoldClass W) = d)
    (φ : PSHom S.toPolyfoldStructure q) (φ' : PSHom (h.structureMap S).toPolyfoldStructure q), φ'.gen = φ.gen ∧
    e = ScMap.mk _ (toPolyfoldStructure_mem hS) q hq φ ∧ e' = ScMap.mk _ (toPolyfoldStructure_map_mem hc hS) q hq φ'

/-- **The pull-backs of a form by corresponding maps correspond.** -/
theorem IsMapOver.isFormMap {hc : h.bundleMap c = c'} {e : ScMap c.polyfold d} {e' : ScMap c'.polyfold d}
    (H : IsMapOver hc e e') {S : StrongPolyfoldBundleStructure p} (hS : ⟦S⟧ = c) {k : ℕ} (τ : ScForm d k) :
    IsFormMap hc S hS (e.pullback k τ) (e'.pullback k τ) := by
  obtain ⟨S₀, hS₀, q, hq, φ, φ', hφ, rfl, rfl⟩ := H
  refine IsFormMap.of_structure (hS := hS₀) hS ?_
  unfold IsFormMap
  rw [← ScForm.mk_toStructure q hq τ, ScMap.pullback_mk, ScMap.pullback_mk, ScForm.toStructure_mk, ScForm.toStructure_mk,
    hφ]
  rfl

/-! ## 5. Perturbations -/

section Pert

variable (hc : h.bundleMap c = c') {s : FredholmSection c} {s' : FredholmSection c'} (hs : IsSectionMap h s.1 s'.1)
  {o : OrientationRep s}

include hs in
private lemma generalPosition_map (a : SectionRep c) (ha : ⟦a⟧ = s.1) {Λ : a.S.A.W → ℚ≥0}
    (hΛ : IsScPlusMultisection a.S.A Λ) (hg : s.1.IsInGeneralPositionWith ⟦ofFunctor a.S a.hS Λ hΛ⟧) :
    s'.1.IsInGeneralPositionWith ⟦ofFunctor (h.structureMap a.S) (mk_structureMap hc a.hS) Λ hΛ⟧ :=
  ⟨sectionRepMap hc a, Λ, hΛ, mk_sectionRepMap hc hs ha, rfl,
    (ScSection.isInGeneralPositionWith_iff_of_rep s.1 s.2 ⟦ofFunctor a.S a.hS Λ hΛ⟧ a ha hΛ
      (ofFunctor a.S a.hS Λ hΛ).comm).1 hg⟩

/-- **Transport of an admissible perturbation**: there is an admissible perturbation of the section of `p'` for the
transported orientation, over which the integrals of the corresponding forms are the same. -/
theorem exists_admissiblePerturbation_map {k : ℕ} {P : OrientedPerturbation s.1 k} (hP : P ∈ admissiblePerturbations o k) :
    ∃ P' ∈ admissiblePerturbations (orientationMap hc hs o) k, ∀ ω ω', IsFormMap hc o.a.S o.a.hS ω ω' →
      P'.integral ω' = P.integral ω := by
  obtain ⟨⟨n, U, hn, hadm⟩, M, hM, rfl⟩ := hP
  let M' : OrientedRegularPerturbation (orientationMap hc hs o).a.S.A (orientationMap hc hs o).a.F k := M
  refine ⟨(ModelPerturbation.ofRegular M').toOrientedPerturbation (orientationMap hc hs o).ha,
    ⟨⟨h.normMap n, h.base.symm ⁻¹' U, controlsCompactness_map hc hs hn, ?_, ?_⟩, M', hM, rfl⟩, fun ω ω' hω => ?_⟩
  · exact isControlledBy_map hc o.a.S o.a.hS _ hadm.1
  · exact generalPosition_map hc hs o.a o.ha _ hadm.2
  · have e1 := ModelPerturbation.integral_toCompact (ModelPerturbation.ofRegular M)
      (ScForm.toStructure o.a.S.toPolyfoldStructure (toPolyfoldStructure_mem o.a.hS) ω)
    have e2 := ModelPerturbation.integral_toCompact (ModelPerturbation.ofRegular M')
      (ScForm.toStructure (h.structureMap o.a.S).toPolyfoldStructure (toPolyfoldStructure_map_mem hc o.a.hS) ω')
    have e1' := e1.trans (ModelPerturbation.integral_ofRegular M _)
    have e2' := e2.trans (ModelPerturbation.integral_ofRegular M' _)
    have e3 := ScForm.mk_toStructure _ (toPolyfoldStructure_mem o.a.hS) ω
    have e4 := ScForm.mk_toStructure _ (toPolyfoldStructure_map_mem hc o.a.hS) ω'
    refine (congrArg (ModelPerturbation.ofRegular M').toCompact.integral e4).symm.trans (e2'.trans (Eq.trans ?_
      (e1'.symm.trans (congrArg (ModelPerturbation.ofRegular M).toCompact.integral e3))))
    exact congrArg (OrientedRegularPerturbation.integral M) hω

/-- **Transport of an admissible perturbation of dimension `0`.** -/
theorem exists_admissiblePointPerturbation_map {P : PointOrientedPerturbation s.1}
    (hP : P ∈ admissiblePointPerturbations o) :
    ∃ P' ∈ admissiblePointPerturbations (orientationMap hc hs o), ∀ ω ω', IsFormMap hc o.a.S o.a.hS ω ω' →
      P'.count ω' = P.count ω := by
  obtain ⟨⟨n, U, hn, hadm⟩, M, hM, rfl⟩ := hP
  let M' : PointPerturbation (orientationMap hc hs o).a.S.A (orientationMap hc hs o).a.F := M
  refine ⟨toPointOrientedPerturbation (orientationMap hc hs o).a M' (orientationMap hc hs o).ha,
    ⟨⟨h.normMap n, h.base.symm ⁻¹' U, controlsCompactness_map hc hs hn, ?_, ?_⟩, M', hM, rfl⟩, fun ω ω' hω => ?_⟩
  · exact isControlledBy_map hc o.a.S o.a.hS _ hadm.1
  · exact generalPosition_map hc hs o.a o.ha _ hadm.2
  · refine (count_pointSuborbifold (orientationMap hc hs o).a M' ω').trans (Eq.trans ?_
      (count_pointSuborbifold o.a M ω).symm)
    exact congrArg (PointPerturbation.count M) hω

/-- **The integrals of the pull-backs by corresponding maps agree.** -/
theorem exists_admissiblePerturbation_map_pullback {k : ℕ} {P : OrientedPerturbation s.1 k}
    (hP : P ∈ admissiblePerturbations o k) : ∃ P' ∈ admissiblePerturbations (orientationMap hc hs o) k,
      ∀ (W : Type u) [TopologicalSpace W] (d : PolyfoldClass W) (e : ScMap c.polyfold d) (e' : ScMap c'.polyfold d),
        IsMapOver hc e e' → ∀ τ, P'.integral (e'.pullback (k + 1) τ) = P.integral (e.pullback (k + 1) τ) := by
  obtain ⟨P', h1, h2⟩ := exists_admissiblePerturbation_map hc hs hP
  exact ⟨P', h1, fun W _ d e e' H τ => h2 _ _ (H.isFormMap _ τ)⟩

/-- **The counts of the pull-backs by corresponding maps agree.** -/
theorem exists_admissiblePointPerturbation_map_pullback {P : PointOrientedPerturbation s.1}
    (hP : P ∈ admissiblePointPerturbations o) : ∃ P' ∈ admissiblePointPerturbations (orientationMap hc hs o),
      ∀ (W : Type u) [TopologicalSpace W] (d : PolyfoldClass W) (e : ScMap c.polyfold d) (e' : ScMap c'.polyfold d),
        IsMapOver hc e e' → ∀ τ, P'.count (e'.pullback 0 τ) = P.count (e.pullback 0 τ) := by
  obtain ⟨P', h1, h2⟩ := exists_admissiblePointPerturbation_map hc hs hP
  exact ⟨P', h1, fun W _ d e e' H τ => h2 _ _ (H.isFormMap _ τ)⟩

end Pert

end BundleHomeo

end GWMemoir.General
