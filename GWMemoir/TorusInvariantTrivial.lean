import GWMemoir.TorusInvariantPert

/-!
# Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})`: the unperturbed solution set is admissible

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for the
flat torus `T^{2n} = E/Λ`, the constant `J₀`, genus `0`, three marked points, `A = 0` and
`0 < δ₀`; in the book, Theorem 16.6.6 (2021 p. 739), Definitions 15.2.1 (p. 688), 15.3.5
(p. 693) and 15.4.2 (p. 702).

On the model `X_Ψ = Σ_{pt} E₀ / Λ'` the section `F = ∂̄_J` reads `v ↦ Dv` in every model chart,
with `D = ∂̄_{J₀}` onto.  So the trivial multisection `Λ₀` is already transversal:

* `AffOrient.isOntoAtLevel_zero` (generic): in a chart where `f` reads `v ↦ T₀ v` with `T₀` onto,
  `T(f, Λ₀)(x)` is onto at every zero `x` of `f` (Definition 15.2.1);
* `AffOrient.isInGeneralPosition_zero` (generic): if moreover the chart has `C = E₀`, the reduced
  tangent space is the tangent space and `(f, Λ₀)` is in general position there;
* `torus_isTransversal`, `torus_isInGeneralPosition`: both hold for `F` and `Λ₀` on `X_Ψ`;
* `torusTrivialSolutionSet`: the perturbed solution set `θ̂ = Λ₀ ∘ ∂̄_J` on `Z_{0,3}(T^{2n})`, for
  the orientation `R` of `∂̄_J` built from the ray of a basis of `E` (`torusRay`);
* `torusOr_isSectionOrientation`, `torusR`: the orientation `o_θ` of the model functor for the
  ray `θ = torusθ` of `Module.finBasis ℝ E`, and the orientation `R` of Definition 16.6.5 it gives;
* **`torus_trivialSolutionSet`**: for every `(n, U)` controlling compactness it is admissible, it
  carries the orientation inherited from `R`, its perturbation is `Λ₀`, and the support of
  `Λ₀ ∘ F` is the set of classes `[ξ_e]` of the constant maps, `e ∈ E`;
* **`torus_invariant_eq_trivial`**: for cocompact `Λ`, the invariant `∫_θ̂ ev^*τ` of Theorem 1.12
  is, for every admissible `θ̂` with the orientation inherited from `R`, the integral over the
  unperturbed solution set.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ### Transversality of `Λ₀` in a chart where the section is linear -/

namespace AffOrient

open StrongBundle StrongRetr MPolyfold

universe u

variable {A : SEP.{u}} {f : A.Obj → A.W} {c : StrongBundleChart A.X.PObj A.P}
  {T : ScOperator c.φ.model.E c.F} {s : c.F 0 → A.Obj → A.W}

/-- In a chart where `f` reads `v ↦ T₀ v`, `(f̂ − 0̂) ∘ r` has derivative `T₀`. -/
theorem subDeriv_zero_eq (hA : IsAffChart A.B f c T s) {z : c.φ.model.E 1}
    (hz : z ∈ c.φ.model.E.lvlSet c.U 1) : subDeriv c f (fiberZero A.P) z = T 0 := by
  have hdom := c.relOpen.isScDomain
  have hsm : IsScSmooth c.U fun u => T 0 u := T.isScSmooth hdom
  have heq : EqOn ((fun y => c.principal f y - c.principal (fiberZero A.P) y) ∘ r c.R)
      (fun u => T 0 u) c.U := fun u hu => by
    have hu' : c.φ.symm u ∈ c.φ.source := c.φ.symm_mapsTo (hA.O_eq ▸ hu)
    simp only [comp_apply, hA.r_eq]
    rw [hA.principal_f u hu]
    change T 0 u - (c (fiberZero A.P (c.φ.symm u))).2 = T 0 u
    rw [c.snd_fiberZero hu', sub_zero]
  have hsm' : IsScSmooth c.U ((fun y => c.principal f y - c.principal (fiberZero A.P) y) ∘ r c.R) :=
    hsm.congr hdom fun u hu => (heq hu).symm
  unfold subDeriv
  rw [scDeriv_eq_of_eqOn_relOpen c.relOpen (hsm' 1).isSc1 (hsm 1).isSc1 subset_rfl subset_rfl
    heq hz]
  exact scDeriv_eq_of_hasFDerivAt c.relOpen (hsm 1).isSc1 hz (T 0).hasFDerivAt

/-- **`T(f, Λ₀)(x)` is onto at a zero of `f` in a chart where `f` reads `v ↦ T₀ v`, `T₀` onto**
(Definition 15.2.1, 2021 p. 688): the one operator of the formal sum is `(f − 0)'(x) = T₀`. -/
theorem isOntoAtLevel_zero (hf : A.E.IsScFredholmSectionFunctor f)
    (hA : IsAffChart A.B f c T s) (hTs : Surjective (T 0)) {x : A.X.PObj.Level 1}
    (hx : A.X.PObj.levelVal 1 x ∈ c.φ.source)
    (hx0 : f (A.X.PObj.levelVal 1 x) = fiberZero A.P (A.X.PObj.levelVal 1 x)) :
    IsOntoAtLevel f (zeroMultisection A) x := by
  intro L hL
  rw [← (mem_support_linearization_zero_iff hf hA.isChart hx hx0 L).1 hL]
  refine (surjective_toIntr_subDeriv_iff hf.1.1 (isScPlusSectionOn_fiberZero isOpen_univ)
    hA.isChart (subset_univ _) hx hx0).2 ?_
  have hz : c.φ.model.E.toBase 1 (levelLift c.φ 1 (A.X.PObj.levelVal 1 x)) =
      c.φ (A.X.PObj.levelVal 1 x) :=
    A.X.PObj.toBase_levelLift c.isChart hx (A.X.PObj.levelVal_mem x)
  intro k _
  obtain ⟨v, hv⟩ := hTs k
  refine ⟨v, hA.mem_T hx _ hz v, ?_⟩
  rw [subDeriv_zero_eq hA (hA.mem_lvlSet hx hz)]
  exact hv

/-- In a chart with `C = E₀` the reduced tangent space is the tangent space. -/
theorem mem_reducedTangentFiber_of_C_univ {φ : MChart A.Obj} (hφ : A.X.PObj.IsChart φ)
    {x : A.X.PObj.Level 1} (hx : A.X.PObj.levelVal 1 x ∈ φ.source) {k : ℕ} {V : ScBanach}
    (Tp : ScIso φ.model.E ((ScBanach.const (Fin k → ℝ)).prod V))
    (hT : φ.model.C = Tp 0 ⁻¹' quadrant k V 0) (hC : φ.model.C = univ)
    (α : A.X.PObj.tangentFiber x) : α ∈ reducedTangentFiber hφ hx Tp := by
  have h0 : ∀ (v : φ.model.E 0) (i : Fin k), (Tp 0 v).1 i = 0 := by
    intro v i
    have h1 : ∀ u : φ.model.E 0, 0 ≤ (Tp 0 u).1 i := fun u => by
      have hu : u ∈ Tp 0 ⁻¹' quadrant k V 0 := by rw [← hT, hC]; exact mem_univ u
      exact hu i
    have h2 := h1 v
    have h3 := h1 (-v)
    rw [map_neg] at h3
    have h4 : (-(Tp 0 v)).1 i = -((Tp 0 v).1 i) := rfl
    rw [h4] at h3
    linarith
  exact Submodule.mem_comap.2 ((mem_minimalSubspaceWith Tp).2 fun i _ => h0 _ i)

/-- **`(f, Λ₀)` is in general position** (Definition 15.3.5, 2021 p. 693) when every point of
`supp(Λ₀ ∘ f)` lies in a chart with `C = E₀` where `f` reads `v ↦ T₀ v`, `T₀` onto. -/
theorem isInGeneralPosition_zero (hf : A.E.IsScFredholmSectionFunctor f)
    (hloc : ∀ x : A.X.PObj.Level 1, 0 < zeroMultisection A (f (A.X.PObj.levelVal 1 x)) →
      ∃ (c : StrongBundleChart A.X.PObj A.P) (T : ScOperator c.φ.model.E c.F)
        (s : c.F 0 → A.Obj → A.W), IsAffChart A.B f c T s ∧ Surjective (T 0) ∧
        A.X.PObj.levelVal 1 x ∈ c.φ.source ∧ c.φ.model.C = univ) :
    IsInGeneralPosition A f (zeroMultisection A) := by
  refine isInGeneralPosition_iff_exists.2 fun x hpos => ?_
  obtain ⟨c, T, s, hA, hTs, hx, hC⟩ := hloc x hpos
  have hx0 : f (A.X.PObj.levelVal 1 x) = fiberZero A.P (A.X.PObj.levelVal 1 x) := by
    have h := (zeroMultisection_pos_iff _).1 hpos
    rwa [hf.1.1.1] at h
  obtain ⟨k, V, Tp, hT⟩ := c.φ.model.isPartialQuadrant
  refine ⟨c.φ, c.isChart, hx, k, V, Tp, hT, fun L hL w => ?_⟩
  obtain ⟨α, hα⟩ := isOntoAtLevel_zero hf hA hTs hx hx0 L hL w
  exact ⟨⟨α, mem_reducedTangentFiber_of_C_univ c.isChart hx Tp hT hC α⟩, hα⟩

end AffOrient

/-! ### The torus model -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q : TorusQ L} (A : SectionAtlas (E := E) sphere3 (fun _ => q)) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (d : ℝ) (k' : ℕ) (δ' : ℝ)
  (hδ : 0 < δ 0)

local notation "J'" => torusJ L J₀ hsq
local notation "FbT" => torusFb L hsq hskew J' A δ h0 hmono d
local notation "h339T" => torusFb_proposition_3_39 L hsq hskew J' A δ h0 hmono d
local notation "cT" => torusCover L hsq hskew J' A δ h0 hmono d
local notation "SEPT" => torusSEP L hsq hskew A δ h0 hmono d
local notation "ιT" => torusFibRep L hsq hskew A δ h0 hmono d k' δ'
local notation "hdT" => torusFibRep_dbarInDom (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d) G k' δ'
local notation "FT" => dbarFunctor (FbT) (h339T) (ιT) (hdT) (cT)
local notation "hfT" => memoir_theorem_1_11_torus L hsq hskew A G δ h0 hmono d k' δ' hδ
local notation "hTFT" => torusU_tangentFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hLFT" => torusU_locallyFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hCR" => torus_crProps L hsq hskew A G δ h0 hmono d k' δ' hδ
local notation "hTs" => crSc_surjective J' G δ h0 hmono hδ 0

open TorusModelOrient AffOrient

include hδ in
/-- Every point of `X_Ψ` lies in a model chart of `IsAffChart` type with `C = E₀`. -/
theorem torus_exists_affChart (y : (SEPT).Obj) :
    ∃ (c : StrongBundleChart (SEPT).X.PObj (SEPT).P)
      (T : ScOperator c.φ.model.E c.F) (s : c.F 0 → (SEPT).Obj → (SEPT).W),
      IsAffChart (SEPT).B (FT) c T s ∧ Surjective (T 0) ∧ y ∈ c.φ.source ∧
        c.φ.model.C = univ :=
  ⟨_, _, _, isAffChart L hsq hskew A G δ h0 hmono d k' δ' y.1 (lift L hsq hskew A δ h0 hmono d y),
    hTs, mem_lift L hsq hskew A δ h0 hmono d y, tChart_model_C L _ _ _⟩

include hδ in
/-- **`(∂̄_J, Λ₀)` is transversal on the model of `Z_{0,3}(T^{2n})`** (Definition 15.2.1, 2021
p. 688): at every constant map `F` reads `v ↦ Dv` with `D` onto. -/
theorem torus_isTransversal :
    IsTransversal (A := SEPT) (FT) (zeroMultisection (SEPT)) := by
  intro x hpos
  have hs : x ∈ (SEPT).X.PObj.smoothSet := mem_smoothSet_of_pos (hfT)
    (isScPlusMultisection_zeroMultisection (SEPT)) hpos
  have hx1 : x ∈ (SEPT).X.PObj.levelSet 1 := mem_iInter.1 hs 1
  refine ⟨hpos, hx1, ?_⟩
  obtain ⟨c, T, s, hA, hT, hx, -⟩ := torus_exists_affChart L hsq hskew A G δ h0 hmono d k' δ' hδ x
  have hx0 : (FT) x = fiberZero (SEPT).P x := by
    have h := (zeroMultisection_pos_iff _).1 hpos
    rwa [(dbarFunctor_mem_fredholm (hCR)).1.1.1 x] at h
  exact isOntoAtLevel_zero (dbarFunctor_mem_fredholm (hCR)) hA hT hx hx0

include hδ in
/-- **`(∂̄_J, Λ₀)` is in general position on the model of `Z_{0,3}(T^{2n})`** (Definition 15.3.5,
2021 p. 693): the model charts have `C = E₀`. -/
theorem torus_isInGeneralPosition :
    IsInGeneralPosition (SEPT) (FT) (zeroMultisection (SEPT)) :=
  isInGeneralPosition_zero (dbarFunctor_mem_fredholm (hCR)) fun _ _ =>
    torus_exists_affChart L hsq hskew A G δ h0 hmono d k' δ' hδ _

/-! ### The orientation of `torusRay` and the trivial solution set -/

/-- The ray of `Λ^max ker D` of the basis `Module.finBasis ℝ E` (`torusRay`). -/
abbrev torusθ : Module.Ray ℝ (maxPow (AffOrient.kerOp (crSc J' G δ h0 hmono))) :=
  torusRay J' G δ h0 hmono rfl (Module.finBasis ℝ E)

/-- **`o_θ` is an orientation of the model functor** (Definition 6.6.16, 2021 p. 225), for the
ray `θ = torusθ` (the proof of `torus_modelOrientable`). -/
theorem torusOr_isSectionOrientation :
    haveI := paracompactSpace_rn_prod (SEPT).X.PObj
    haveI := paracompactSpace_rn_pullback (SEPT).B
    IsSectionOrientation (FT) (hfT).toIsScFredholmSection
      (torusOr L hsq hskew A G δ h0 hmono d k' δ' hδ (torusθ L hsq A G δ h0 hmono)) := by
  have := paracompactSpace_rn_prod (SEPT).X.PObj
  have := paracompactSpace_rn_pullback (SEPT).B
  have := paracompactSpace_rn_rn_prod (SEPT).X.PObj
  have := paracompactSpace_rn_rn_pullback (SEPT).B
  have hX := torusDbarRep_isTame L hsq hskew A δ h0 hmono d
  have hbump := torusDbarRep_bump L hsq hskew A δ h0 hmono d
    (torus_admitsBumpFunctions L hsq hskew A δ h0 hmono d)
  refine (isSectionOrientation_iff hX hbump (hfT) hbump.hasScPlusSectionsThrough _).2 fun _ _ a =>
    orFunctorMap_apply_eq_of_local hX hbump (hfT) hbump.hasScPlusSectionsThrough _
      (fun x hx => ?_) a
  exact exists_isContinuousOrientation_of_eq_orθ hX hbump (hfT)
    (isAffChart L hsq hskew A G δ h0 hmono d k' δ' x.1 (lift L hsq hskew A δ h0 hmono d x))
    (hTs) (torusθ L hsq A G δ h0 hmono)
    (torusOr L hsq hskew A G δ h0 hmono d k' δ' hδ (torusθ L hsq A G δ h0 hmono))
    (fun y hyc hs => toChartOr_torusOr L hsq hskew A G δ h0 hmono d k' δ' hδ _ x.1
      (lift L hsq hskew A δ h0 hmono d x) y hyc hs) hx (mem_lift L hsq hskew A δ h0 hmono d x)

/-- **The orientation `R` of `∂̄_J` on `Z_{0,3}(T^{2n})`** (2021 Definition 16.6.5, p. 739): the
model representative with the orientation `o_θ` of the ray `θ = torusθ` of a basis of `E`. -/
abbrev torusR : OrientationRep (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)) :=
  torusOrientationRep L hsq hskew A G δ h0 hmono d k' δ' hδ
    (torus_admitsBumpFunctions L hsq hskew A δ h0 hmono d)
    (torusOr L hsq hskew A G δ h0 hmono d k' δ' hδ (torusθ L hsq A G δ h0 hmono))
    (torusOr_isSectionOrientation L hsq hskew A G δ h0 hmono d k' δ' hδ)

/-- The standing inputs of Theorem 16.6.6 in the model of `R`: tame germ data and the index
`2n = dim E` at every smooth point (Theorem 4.6). -/
theorem torusR_canonicalInput {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E) :
    CanonicalInput_all (torusR L hsq hskew A G δ h0 hmono d k' δ' hδ) (m' + 1) :=
  ⟨hfT, by
    rw [hm]
    exact torus_index_4_6 L hsq hskew A G δ h0 hmono d k' δ' hδ _ rfl⟩

/-- **The unperturbed solution set `θ̂ = Λ₀ ∘ ∂̄_J` of `Z_{0,3}(T^{2n})`** (2021 p. 739), for
`(n, U)` controlling compactness and `m' + 1 = dim E`, with the orientation inherited from `R`. -/
abbrev torusTrivialSolutionSet {n : (torusV L hsq hskew J' A δ h0 hmono d).groupoid.OrbitSpace → ℝ}
    {U' : Set (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace}
    (hcc : (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1.ControlsCompactness
      n U') {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E) :
    OrientedPerturbation (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1 m' :=
  trivialSolutionSet (torus_admitsBumpFunctions L hsq hskew A δ h0 hmono d)
    (torus_boundary L hsq hskew A δ h0 hmono d) hcc.1 hcc.2.1 hcc _
    (torusR_canonicalInput L hsq hskew A G δ h0 hmono d k' δ' hδ hm)
    (torus_isTransversal L hsq hskew A G δ h0 hmono d k' δ' hδ)

/-- **Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})`: no perturbation is needed** (p. 9; 2021 Theorem
16.6.6, Definitions 15.2.1, 15.3.5, 15.4.2), for `0 < δ₀` and `m' + 1 = dim E`.  For every
`(n, U)` controlling compactness, the trivial perturbation `Λ₀` gives an admissible perturbed
solution set with the orientation inherited from `R`; its function is `Λ₀ ∘ F`, whose support is
the set of classes `[ξ_e]` of the constant maps. -/
theorem torus_trivialSolutionSet
    {n : (torusV L hsq hskew J' A δ h0 hmono d).groupoid.OrbitSpace → ℝ}
    {U' : Set (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace}
    (hcc : (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1.ControlsCompactness
      n U') {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E) :
    (torusTrivialSolutionSet L hsq hskew A G δ h0 hmono d k' δ' hδ hcc hm).IsAdmissible n U' ∧
      IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P)
        (torusR L hsq hskew A G δ h0 hmono d k' δ' hδ)
        (torusTrivialSolutionSet L hsq hskew A G δ h0 hmono d k' δ' hδ hcc hm) ∧
      (trivialPerturbation (torus_admitsBumpFunctions L hsq hskew A δ h0 hmono d)
        (torus_boundary L hsq hskew A δ h0 hmono d) hcc.1 hcc.2.1 hcc _
        (torusR_canonicalInput L hsq hskew A G δ h0 hmono d k' δ' hδ hm)
        (torus_isTransversal L hsq hskew A G δ h0 hmono d k' δ' hδ)).Λ =
        zeroMultisection (SEPT) ∧
      EpGroupoid.supp (fun z => (zeroMultisection (SEPT) ((FT) z) : ℚ)) =
        range (torusCstObj L hsq hskew A δ h0 hmono d) := by
  refine ⟨trivialSolutionSet_isAdmissible _ _ _ _ _ _ _ _
      (torus_isInGeneralPosition L hsq hskew A G δ h0 hmono d k' δ' hδ),
    trivialSolutionSet_isInheritedFrom _ _ _ _ _ _ _ _, rfl, ?_⟩
  rw [supp_zeroMultisection_comp (dbarFunctor_mem_fredholm (hCR)).1.1.1]
  ext x
  exact (torus_dbar_zero_iff L hsq hskew A G δ h0 hmono d k' δ' x).trans
    ⟨fun ⟨e, he⟩ => ⟨e, he.symm⟩, fun ⟨e, he⟩ => ⟨e, he.symm⟩⟩

/-- **The invariant of Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})` is the integral over the
unperturbed solution set** (p. 9; 2021 Theorem 16.6.6), for cocompact `Λ`, `0 < δ₀`,
`m' + 1 = dim E` and any sc-smooth `ev : Z → W'`: there is `(n, U)` controlling compactness such
that for every admissible `θ̂` with the orientation inherited from `R` and every closed `τ`,
`∫_θ̂ ev^*τ = ∫_{Λ₀ ∘ ∂̄_J} ev^*τ`. -/
theorem torus_invariant_eq_trivial (hL : L.Cocompact) {m' : ℕ}
    (hm : m' + 1 = Module.finrank ℝ E)
    {W' : Type 1} [TopologicalSpace W'] {dW : PolyfoldClass W'}
    (ev : ScMap (gwBundle (hTFT) (hLFT) (FbT) (h339T) (cT)).polyfold dW) :
    ∃ (n : (torusV L hsq hskew J' A δ h0 hmono d).groupoid.OrbitSpace → ℝ)
      (U' : Set (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace)
      (hcc : (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1.ControlsCompactness
        n U'),
      ∀ P : OrientedPerturbation
          (dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)).1 m',
        P.IsAdmissible n U' →
        IsInheritedFrom (fun o P => IsCanonicalPerturbation o.hF.2 o.hsec o.o P)
          (torusR L hsq hskew A G δ h0 hmono d k' δ' hδ) P →
        ∀ τ : ScForm dW (m' + 1), ScForm.d τ = 0 →
          P.integral (ScMap.pullback ev (m' + 1) τ) =
            (torusTrivialSolutionSet L hsq hskew A G δ h0 hmono d k' δ' hδ hcc hm).integral
              (ScMap.pullback ev (m' + 1) τ) := by
  obtain ⟨n, U', hcc, -, hind⟩ := memoir_theorem_1_12_torus L hsq hskew A G δ h0 hmono d k' δ' hδ
    (torus_admitsBumpFunctions L hsq hskew A δ h0 hmono d)
    (torus_gromovCompactness L hsq hskew A G δ h0 hmono d k' δ' hδ hL) hm
    (torusR L hsq hskew A G δ h0 hmono d k' δ' hδ) rfl ev
  obtain ⟨hQa, hQi, -⟩ := torus_trivialSolutionSet L hsq hskew A G δ h0 hmono d k' δ' hδ hcc hm
  refine ⟨n, U', hcc, fun P hP hPi τ hτ => ?_⟩
  have h := hind P _ hP hPi hQa hQi τ hτ 0
  rwa [map_zero, add_zero] at h

end GWMemoir
