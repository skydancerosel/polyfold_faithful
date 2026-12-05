import GWMemoir.TorusSheetChart

/-!
# Memoir Theorem 1.12 on `Z_{0,3}(T^{2n})`: the kernel structures along the constant maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9); in the
book, Theorem 15.4.1 and Definition 15.4.2 (2021 pp. 701–702), Definition 9.3.5 (p. 426).

* `kernelBranching_sAll_eq_fiberZero` (generic): the local sections of a structure described by
  kernels for the trivial multisection `Λ₀` are the zero section.
* `EpLocal.exists_restrict_mem_sheets_subset_sheet` (generic): the restriction of an oriented tame
  structure to a smaller neighbourhood with sheets in the integration class, sheet by sheet.
* `torus_chartVec_tangent`: in a model chart restricted to the domain `O` of the local sections,
  the chart vectors of `T_yMᵢ` are `ker D₀ = {ξ_v}`.
* `torus_mem_frames`: a frame of `T_yMᵢ` reading `ξ_{b₁}, …, ξ_{bₙ}` there is positive for the
  canonical orientation of `o_θ`, `θ = torusθ` (the sign `+1`).
* `torus_exists_kernelBranching`: the canonical orientation of the trivial perturbation is
  represented near `[ξ_e₀]` by a structure described by kernels.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace MeasureTheory

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass Polyfold.SBLocalization
open GroupoidalCategory GroupoidalCategory.BasicConstruction
  GCT.VectorBundle.StrongPolyfoldBundleConstruction

section Generic
universe u
variable {A : SEP.{u}}

/-- **The local sections of a structure described by kernels for `Λ₀` are the zero section**
(Definition 13.2.1, 2021; the weights are positive and `Λ₀` is supported on the zero section). -/
theorem kernelBranching_sAll_eq_fiberZero {f : A.Obj → A.W} {x : A.Obj}
    (K : KernelBranching A f (zeroMultisection A) x) (j : Fin K.k) {y : A.Obj} (hy : y ∈ K.O) :
    K.sAll j y = fiberZero A.P y := by
  classical
  have hP : A.P (K.sAll j y) = y := (K.isLocalRep.2.1 j).1 y hy
  have h := K.isLocalRep.2.2.2 (K.sAll j y) (by rw [hP]; exact hy)
  have hpos : 0 < zeroMultisection A (K.sAll j y) := by
    rw [h]
    refine lt_of_lt_of_le (K.isLocalRep.1 j) ?_
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i =>
      if K.sAll j y = K.sAll i (A.P (K.sAll j y)) then K.σAll i else 0)
      (fun i _ => by positivity) (Finset.mem_univ j))
    rw [hP, if_pos rfl]
  have := (zeroMultisection_pos_iff _).1 hpos
  rwa [hP] at this

/-- The wedge of a family does not change under a reindexing by `Fin.cast`. -/
theorem wedge_comp_cast {N : Type*} [AddCommGroup N] [Module ℝ N] {n n' : ℕ} (h : n = n')
    (w : Fin n' → N) (h1 : n = Module.finrank ℝ N) (h2 : n' = Module.finrank ℝ N) :
    wedge (fun j => w (Fin.cast h j)) h1 = wedge w h2 := by
  subst h; rfl

/-- Equal nonzero vectors span equal rays. -/
theorem rayOfNeZero_congr {N : Type*} [AddCommGroup N] [Module ℝ N] {x x' : N} (h : x = x')
    (hx : x ≠ 0) (hx' : x' ≠ 0) : rayOfNeZero ℝ x hx = rayOfNeZero ℝ x' hx' := by
  subst h; rfl

end Generic

namespace EpLocal

open Polyfold.EpGroupoid

universe u

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj]
  [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}
  {n : ℕ} {Ω : Type*} [AddCommGroup Ω] [Module ℝ Ω] {Θ : Obj → ℚ}
  {T : Obj → X.PObj.OrTangent →₀ ℚ}

open scoped Classical in
/-- **An oriented tame structure inside a given open neighbourhood with sheets in the integration
class** (Definition 9.3.5, 2021 p. 426), as `exists_restrict_mem_sheets_subset`, with each sheet the
restriction of a sheet of the given structure, oriented by the same tangent orientations. -/
theorem exists_restrict_mem_sheets_subset_sheet (F : X.FormEval n Ω)
    (htame : ∀ N V : Set Obj, X.PObj.IsSmoothSubmanifold N → X.PObj.HasTameInducedStructure N →
      IsOpen V → X.PObj.HasTameInducedStructure (N ∩ V))
    {x : Obj} (C₀ : X.OrientedTameStructure n Θ x) (hC₀ : C₀.Represents T) {W' : Set Obj}
    (hW' : IsOpen W') (hxW' : x ∈ W') :
    ∃ C : X.OrientedTameStructure n Θ x, (∀ i, C.M i ∈ F.sheets) ∧ C.Represents T ∧
      C.U ⊆ W' ∧ C.U ⊆ C₀.U ∧ ∀ i, ∃ j, C.M i = C₀.M j ∩ C.U ∧
        ∀ y ∈ C.M i, (C.orient i).tangent y = (C₀.orient j).tangent y := by
  choose V hV hxV hVS using fun i =>
    F.exists_mem_sheets (C₀.isSubmanifoldOfDim i) (C₀.mem_M i)
  set W := (⋂ i, V i) ∩ W' with hW
  have hWo : IsOpen W := (isOpen_iInter_of_finite hV).inter hW'
  have hxW : x ∈ W := ⟨mem_iInter.2 hxV, hxW'⟩
  obtain ⟨R', hR'sub, hR'Φ, -⟩ := exists_naturalRep_shrink X C₀.rep hWo hxW
  have hsubU : R'.U ⊆ C₀.U := fun y hy => C₀.U_eq ▸ (hR'sub hy).2
  let C : X.OrientedTameStructure n Θ x :=
    { toLocalBranchingStructure :=
        C₀.toLocalBranchingStructure.restrict R'.isOpen_U R'.mem_U hsubU
      rep := R'
      U_eq := rfl
      hasPropernessProperty := C₀.hasPropernessProperty.mono R'.isOpen_U hsubU
      hasTameInducedStructure := fun i =>
        htame _ _ (C₀.isSmoothSubmanifold i) (C₀.hasTameInducedStructure i) R'.isOpen_U
      isSubmanifoldOfDim := fun i => (C₀.isSubmanifoldOfDim i).inter_isOpen R'.isOpen_U
      orient := fun i => (C₀.orient i).restrict R'.isOpen_U }
  refine ⟨C, fun i => ?_, fun y hy hys => ?_, fun y hy => (hR'sub hy).1.2, hsubU,
    fun i => ⟨i, rfl, fun y hy => (C₀.orient i).restrict_tangent R'.isOpen_U hy.2⟩⟩
  · have e : C.M i = (C₀.M i ∩ V i) ∩ R'.U := by
      change C₀.M i ∩ R'.U = _
      rw [inter_assoc, inter_eq_right.2 fun y hy => mem_iInter.1 (hR'sub hy).1.1 i]
    rw [e]
    exact FormEval.inter_mem_sheets (hVS i) R'.isOpen_U
  · have hyU' : y ∈ R'.U := hy
    rw [hC₀ y (hsubU hy) hys, C₀.orientedSum_eq_sum_ite, C.orientedSum_eq_sum_ite]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hiff : y ∈ C.M i ↔ y ∈ C₀.M i := ⟨fun h => h.1, fun h => ⟨h, hyU'⟩⟩
    have ht : (C.orient i).tangent y = (C₀.orient i).tangent y :=
      (C₀.orient i).restrict_tangent R'.isOpen_U hyU'
    by_cases h : y ∈ C₀.M i
    · rw [if_pos h, if_pos (hiff.2 h), ht]
      rfl
    · rw [if_neg h, if_neg (fun h' => h (hiff.1 h'))]

end EpLocal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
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
local notation "E₀" => secSc A δ h0 hmono
local notation "ιT" => torusFibRep L hsq hskew A δ h0 hmono d k' δ'
local notation "hdT" => torusFibRep_dbarInDom (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d) G k' δ'
local notation "FT" => dbarFunctor (FbT) (h339T) (ιT) (hdT) (cT)
local notation "hz0" => zero_mem_secSc_smooth A δ h0 hmono
local notation "hfT" => memoir_theorem_1_11_torus L hsq hskew A G δ h0 hmono d k' δ' hδ
local notation "hTs" => crSc_surjective J' G δ h0 hmono hδ 0
local notation "KT" => AffOrient.kerOp (crSc J' G δ h0 hmono)
local notation "cstT" => torusCstObj L hsq hskew A δ h0 hmono d
local notation "hTFT" => torusU_tangentFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hLFT" => torusU_locallyFaithful (L := L) (hsq := hsq) (hskew := hskew) (A := A)
  (δ := δ) (h0 := h0) (hmono := hmono) (d := d)
local notation "hCR" => torus_crProps L hsq hskew A G δ h0 hmono d k' δ' hδ
local notation "sT" => dbarSection (hTFT) (hLFT) (FbT) (h339T) (ιT) (hdT) (cT) (hCR)
local notation "ψT" => torusψ L hsq hskew A δ h0 hmono d
local notation "RT" => torusR L hsq hskew A G δ h0 hmono d k' δ' hδ

open TorusModelOrient MPolyfold AffOrient StrongBundle StrongRetr

/-- **The sign `+1`** (Theorem 15.4.1, Definition 15.4.2, 2021 pp. 701–702; for Memoir Theorem
1.12, p. 9): in a structure described by kernels for `Λ₀`, a frame of `T_yMᵢ` whose chart vectors
in a model chart restricted to `O` are `ξ_{b₁}, …, ξ_{bₙ}`, `b = Module.finBasis ℝ E`, is positive
for the orientation induced by `o_θ`, `θ = torusθ`. -/
theorem torus_mem_frames {x : (SEPT).Obj}
    (K : KernelBranching (SEPT) (FT) (zeroMultisection (SEPT)) x) {i : K.ι} {y : (SEPT).Obj}
    (hy : y ∈ K.M i) (a : TorusE A δ h0 hmono)
    (hyc : y ∈ ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter K.isOpen_O).φ.source)
    (h : K.dim i = Module.finrank ℝ E) (v : Fin (K.dim i) → (SEPT).X.PObj.TangentSpace)
    (hv : ∀ j, v j ∈ (SEPT).X.PObj.submanifoldTangent (K.M i) y)
    (hcv : ∀ j, chartVec ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter
      K.isOpen_O).isChart (v j) = cstSc0 (A := A) δ h0 hmono (Module.finBasis ℝ E (Fin.cast h j))) :
    v ∈ K.frames (RT).hF.2 (RT).hsec (RT).o i y := by
  set c' := (mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter K.isOpen_O with hc'
  have hA' := (isAffChart L hsq hskew A G δ h0 hmono d k' δ' PUnit.unit a).restrictInter K.isOpen_O
  have hf : (SEPT).B.IsScFredholmSection (FT) := (hfT).toIsScFredholmSection
  have hys := K.smooth i y hy
  have hsub : c'.φ.source ⊆ K.O := fun _ h => h.2
  have hs0 : EqOn (fiberZero (SEPT).P) (K.s i) c'.φ.source := fun z hz =>
    (kernelBranching_sAll_eq_fiberZero K _ (hsub hz)).symm
  set p := chartPtOf c' hA'.isChart hyc hys with hp
  have hD : ∀ w : ↥p.T, ((subOp hf.isScSmooth (K.isScPlus i) p hsub (K.eq_of_mem hy) w : ↥p.K) :
      p.c.F 0) = (crSc J' G δ h0 hmono 0 : _ →L[ℝ] _) w.1 := fun w => by
    change subDeriv c' (FT) (K.s i) p.z w.1 = _
    rw [subDeriv_eq_of_eqOn_zero hA' hf.isScSmooth hs0 p.mem_U]
    rfl
  have hN : Submodule.map (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0)
      (LinearMap.ker ((subOp hf.isScSmooth (K.isScPlus i) p hsub (K.eq_of_mem hy) :
        ↥p.T →L[ℝ] ↥p.K) : ↥p.T →ₗ[ℝ] ↥p.K)) = KT :=
    SetLike.coe_injective ((kerSet_eq_coe_map_ker hf.isScSmooth (K.isScPlus i) p hsub
      (K.eq_of_mem hy)).symm.trans (kerSet_eq_kerOp hA' hf.isScSmooth hs0 p.mem_U))
  have hfin : Module.finrank ℝ (KT) = K.dim i := by
    rw [h]; exact (kerCrScEquiv J' G δ h0 hmono).finrank_eq.symm
  have hsurj : Surjective (subOp hf.isScSmooth (K.isScPlus i) p hsub (K.eq_of_mem hy)) :=
    (surjective_subOp_iff hf.isScSmooth (K.isScPlus i) p hsub (K.eq_of_mem hy)).2
      (K.onto i y hy c' hA'.isChart hsub hyc p.z p.toBase_z)
  have hfin' : Module.finrank ℝ ↥(Submodule.map (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0)
      (LinearMap.ker ((subOp hf.isScSmooth (K.isScPlus i) p hsub (K.eq_of_mem hy) :
        ↥p.T →L[ℝ] ↥p.K) : ↥p.T →ₗ[ℝ] ↥p.K))) = K.dim i := by rw [hN]; exact hfin
  have hmem : ∀ j, chartVec c'.isChart (v j) ∈ KT := fun j => by
    rw [hcv j]; exact crSc_cstSc0 J' G δ h0 hmono _
  have hw : wedge (fun j => (⟨chartVec c'.isChart (v j), hmem j⟩ : ↥(KT))) hfin.symm =
      wedge (fun j => kerCrScEquiv J' G δ h0 hmono (Module.finBasis ℝ E j))
        ((kerCrScEquiv J' G δ h0 hmono).finrank_eq) := by
    rw [← wedge_comp_cast h _ hfin.symm]
    congr 1
    funext j
    exact Subtype.ext (hcv j)
  have hne : wedge (fun j => (⟨chartVec c'.isChart (v j), hmem j⟩ : ↥(KT))) hfin.symm ≠ 0 := by
    rw [hw]; exact wedge_equiv_ne_zero rfl _ _
  rw [K.frames_eq_chart hf (RT).hsec (RT).o hy hA'.isChart hyc hsub hsurj hfin']
  refine (mem_kerFrames_iff hf K.isOpen_O (K.isScPlus i) p hsub (K.eq_of_mem hy) hys (RT).hsec
    hsurj _ _ hfin' rfl (subOp_mem_linSet hf K.isOpen_O (K.isScPlus i) p hsub (K.eq_of_mem hy) hys
      (RT).hsec) hsurj hN hfin v).2 ⟨hv, hmem, hne, ?_⟩
  have ho := toChartOr_torusOr_restrictInter L hsq hskew A G δ h0 hmono d k' δ' hδ
    (torusθ L hsq A G δ h0 hmono) PUnit.unit a K.isOpen_O y hyc hys
  have hk := hA'.orKer_orθ hf (hTs) (torusθ L hsq A G δ h0 hmono) hyc _
    (exists_lift_of_smooth _ hyc hys).choose_spec hys
    (subOp_mem_linSet hf K.isOpen_O (K.isScPlus i) p hsub (K.eq_of_mem hy) hys (RT).hsec) hD
    hsurj hN
  refine Eq.trans ?_ (hk.trans (rayOfNeZero_congr hw.symm _ _))
  exact congrArg (fun o => p.orKer o _ hsurj hN) ho

include hδ in
/-- **`T_yMᵢ = ker D₀`** (2021 pp. 701–702): in a model chart restricted to `O`, the chart vectors
of the tangent space of a sheet are the constants `ξ_v`. -/
theorem torus_chartVec_tangent {x : (SEPT).Obj}
    (K : KernelBranching (SEPT) (FT) (zeroMultisection (SEPT)) x) {i : K.ι} {y : (SEPT).Obj}
    (hy : y ∈ K.M i) (a : TorusE A δ h0 hmono)
    (hyc : y ∈ ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter K.isOpen_O).φ.source) :
    chartVec ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter K.isOpen_O).isChart ''
      (SEPT).X.PObj.submanifoldTangent (K.M i) y = (KT : Set ((E₀) 0)) := by
  have hA' := (isAffChart L hsq hskew A G δ h0 hmono d k' δ' PUnit.unit a).restrictInter K.isOpen_O
  have hf : (SEPT).B.IsScFredholmSection (FT) := (hfT).toIsScFredholmSection
  have hsub : ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter K.isOpen_O).φ.source
      ⊆ K.O := fun _ h => h.2
  have hs0 : EqOn (fiberZero (SEPT).P) (K.s i)
      ((mChart L hsq hskew A δ h0 hmono d PUnit.unit a).restrictInter K.isOpen_O).φ.source :=
    fun z hz => (kernelBranching_sAll_eq_fiberZero K _ (hsub hz)).symm
  rw [K.tangent_eq i y hy _ hA'.isChart hsub hyc _ (chartPtOf _ hA'.isChart hyc (K.smooth i y hy)).toBase_z]
  exact kerSet_eq_kerOp hA' hf.isScSmooth hs0 (chartPtOf _ hA'.isChart hyc (K.smooth i y hy)).mem_U

/-- **The canonical orientation of the trivial perturbation near `[ξ_e₀]` is described by
kernels** (Theorem 15.4.1, Definition 15.4.2, 2021 pp. 701–702; Memoir Theorem 1.12, p. 9). -/
theorem torus_exists_kernelBranching
    {n : (torusV L hsq hskew J' A δ h0 hmono d).groupoid.OrbitSpace → ℝ}
    {U' : Set (torusCat L hsq hskew A δ h0 hmono d).OrbitSpace}
    (hcc : (sT).1.ControlsCompactness n U') {m' : ℕ} (hm : m' + 1 = Module.finrank ℝ E) (e₀ : E) :
    ∃ (K : KernelBranching (SEPT) (FT) (zeroMultisection (SEPT)) (cstT e₀))
      (hc : K.FramesContinuous (RT).hF.2 (RT).hsec (RT).o) (hn : ∀ i, K.dim i = m' + 1),
      (K.toOrientedTame hc hn).Represents
        (torusTrivialPert L hsq hskew A G δ h0 hmono d k' δ' hδ hcc hm).T := by
  have hsupp := (torus_trivialSolutionSet L hsq hskew A G δ h0 hmono d k' δ' hδ hcc hm).2.2.2
  have hx : cstT e₀ ∈ EpGroupoid.supp (fun z =>
      ((torusTrivialPert L hsq hskew A G δ h0 hmono d k' δ' hδ hcc hm).Λ ((FT) z) : ℚ)) := by
    change cstT e₀ ∈ EpGroupoid.supp (fun z => (zeroMultisection (SEPT) ((FT) z) : ℚ))
    rw [hsupp]; exact mem_range_self e₀
  exact (trivialPerturbation_isCanonical (torus_admitsBumpFunctions L hsq hskew A δ h0 hmono d)
    (torus_boundary L hsq hskew A δ h0 hmono d) hcc.1 hcc.2.1 hcc (RT)
    (torusR_canonicalInput L hsq hskew A G δ h0 hmono d k' δ' hδ hm)
    (torus_isTransversal L hsq hskew A G δ h0 hmono d k' δ' hδ)).2 (cstT e₀) hx

end GWMemoir
