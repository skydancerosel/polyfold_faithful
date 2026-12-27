import SFT.Lift.ReducedKernel
import Polyfold.Chapter15.Transversality

/-!
# The sheets of the solution set and the operators of the linearization

HWZ, *Polyfold and Fredholm Theory* (2021), Theorem 15.1.1, Theorem 15.2.5 and pp. 701–702.

Let `K` be a local branching structure of `Λ ∘ f` which is described by kernels. At a smooth object `x` of its domain the operators `L` of the linearization `T(f, Λ)(x)` belong to the sheets `Mₐ` through `x`, and `T_xMₐ = ker L`.

* `kerCarrier L`: the kernel of `L` as a set of tangent vectors;
* `exists_sheet_of_mem_support`, `exists_mem_support_of_sheet`: the two directions;
* `mem_boundaryStratum_iff_degIndex`: in general position `x` lies in the boundary stratum of a sheet through `x` if and only if `d_X(x) = 1`.
-/

universe u

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module

noncomputable section

namespace Polyfold

namespace SBLocalization

open StrongBundle StrongRetr MPolyfold Linearization15 EpGroupoid

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1}

/-- **The kernel of an operator `T_xX → W_x`** as a set of tangent vectors of `X`. -/
def kerCarrier (L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}) : Set A.X.PObj.TangentSpace := Subtype.val '' (LinearMap.ker L : Set (A.X.PObj.tangentFiber x))

variable {Λ : A.W → ℚ≥0} {x₀ : A.Obj}

/-- The operator `(f - sₐ)'(x)` and the sheet `Mₐ`. -/
theorem submanifoldTangent_eq_kerCarrier (hF : A.E.IsScFredholmSectionFunctor f) (K : KernelBranching A f Λ x₀) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) {a : K.ι} (hy : A.X.PObj.levelVal 1 x ∈ K.M a)
    {c : StrongBundleChart A.X.PObj A.P} (hc : A.B.IsChart c) (hsub : c.φ.source ⊆ K.O) (hyc : A.X.PObj.levelVal 1 x ∈ c.φ.source) :
    A.X.PObj.submanifoldTangent (K.M a) (A.X.PObj.levelVal 1 x) = kerCarrier (toIntr c hyc (subDeriv c f (K.sAll (K.idx a)) (levelLift c.φ 1 (A.X.PObj.levelVal 1 x)))) := by
  have hfs : f (A.X.PObj.levelVal 1 x) = K.sAll (K.idx a) (A.X.PObj.levelVal 1 x) := ((K.M_eq a) ▸ hy).2
  set p := chartPtOf c hc hyc hys with hp
  have hr : Reads p (toIntr c hyc (subDeriv c f (K.sAll (K.idx a)) (levelLift c.φ 1 (A.X.PObj.levelVal 1 x)))) (subOp hF.2.isScSmooth (K.isLocalRep.2.1 (K.idx a)) p hsub hfs) := reads_toIntr hF.2.isScSmooth (K.isLocalRep.2.1 (K.idx a)) hc hsub hyc hys hfs
  have h1 : chartVec p.c.isChart '' A.X.PObj.submanifoldTangent (K.M a) (A.X.PObj.levelVal 1 x) = kerSet p.c f (K.sAll (K.idx a)) p.z := K.tangent_eq a _ hy c hc hsub hyc p.z p.toBase_z
  rw [kerSet_eq_coe_map_ker hF.2.isScSmooth (K.isLocalRep.2.1 (K.idx a)) p hsub hfs] at h1
  have hinj := chartVec_injOn p.c.isChart p.mem_source
  ext α
  constructor
  · intro hα
    have h2 : A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α) = A.X.PObj.levelVal 1 x := hα.1
    have h3 : A.X.PObj.tangentProj α = x := A.X.PObj.levelVal_injective 1 h2
    refine ⟨⟨α, h3⟩, (hr.mem_ker_iff ⟨α, h3⟩).1 ?_, rfl⟩
    exact h1.subset ⟨α, hα, rfl⟩
  · rintro ⟨β, hβ, rfl⟩
    obtain ⟨α, hα, h2⟩ := h1.superset ((hr.mem_ker_iff β).2 hβ)
    have h3 : α = β.1 := hinj hα.1 (congrArg _ β.2) h2
    exact h3 ▸ hα

/-- **Every operator of the linearization belongs to a sheet.** -/
theorem exists_sheet_of_mem_support (hF : A.E.IsScFredholmSectionFunctor f) (K : KernelBranching A f Λ x₀) (hyU : A.X.PObj.levelVal 1 x ∈ K.U) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet)
    {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (hL : L ∈ (linearization f Λ x).support) :
    ∃ a, A.X.PObj.levelVal 1 x ∈ K.M a ∧ A.X.PObj.submanifoldTangent (K.M a) (A.X.PObj.levelVal 1 x) = kerCarrier L := by
  have hyc := K.mem_chart (K.U_subset hyU)
  rw [linearization_eq hF ⟨K.O, K.isOpen_O, _, K.sAll, K.σAll, K.isLocalRep, _, K.isChart_chart _, K.chart_subset _, hyc⟩] at hL
  obtain ⟨j, hj, rfl⟩ := (mem_support_linSumIntr_iff hF.1.1.1 K.isLocalRep.1 (fun i z hz => (K.isLocalRep.2.1 i).1 z hz) (K.chart_subset _) hyc L).1 hL
  obtain ⟨a, rfl⟩ := K.mem_range j _ hyU hj.symm
  have hy : A.X.PObj.levelVal 1 x ∈ K.M a := by rw [K.M_eq]; exact ⟨hyU, hj.symm⟩
  exact ⟨a, hy, submanifoldTangent_eq_kerCarrier hF K hys hy (K.isChart_chart _) (K.chart_subset _) hyc⟩

/-- **Every sheet through `x` has an operator.** -/
theorem exists_mem_support_of_sheet (hF : A.E.IsScFredholmSectionFunctor f) (K : KernelBranching A f Λ x₀) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) {a : K.ι} (hy : A.X.PObj.levelVal 1 x ∈ K.M a) :
    ∃ L ∈ (linearization f Λ x).support, A.X.PObj.submanifoldTangent (K.M a) (A.X.PObj.levelVal 1 x) = kerCarrier L := by
  have hyU := K.subset_U a hy
  have hyc := K.mem_chart (K.U_subset hyU)
  refine ⟨_, ?_, submanifoldTangent_eq_kerCarrier hF K hys hy (K.isChart_chart _) (K.chart_subset _) hyc⟩
  rw [linearization_eq hF ⟨K.O, K.isOpen_O, _, K.sAll, K.σAll, K.isLocalRep, _, K.isChart_chart _, K.chart_subset _, hyc⟩]
  exact (mem_support_linSumIntr_iff hF.1.1.1 K.isLocalRep.1 (fun i z hz => (K.isLocalRep.2.1 i).1 z hz) (K.chart_subset _) hyc _).2 ⟨K.idx a, ((K.M_eq a) ▸ hy).2.symm, rfl⟩

/-- **In general position the boundary stratum of a sheet is the set of its points with `d_X = 1`.** -/
theorem mem_boundaryStratum_iff_degIndex (hX : A.X.PObj.IsTame) (hF : A.E.IsScFredholmSectionFunctor f) (K : KernelBranching A f Λ x₀) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet)
    (hgp : IsInGeneralPositionAt f Λ (A.X.PObj.levelVal 1 x)) {a : K.ι} (hy : A.X.PObj.levelVal 1 x ∈ K.M a) :
    A.X.PObj.levelVal 1 x ∈ A.X.PObj.boundaryStratum (K.M a) ↔ A.X.PObj.degIndex (A.X.PObj.levelVal 1 x) = 1 := by
  obtain ⟨L, hL, hLt⟩ := exists_mem_support_of_sheet hF K hys hy
  obtain ⟨h1, h2⟩ := hgp
  rw [show A.X.PObj.levelMk 1 (A.X.PObj.levelVal 1 x) h1 = x from A.X.PObj.levelVal_injective 1 (A.X.PObj.levelVal_levelMk 1 _ h1)] at h2
  obtain ⟨c⟩ := A.X.PObj.nonempty_presentedChart (A.X.PObj.levelVal 1 x)
  have h3 := h2 L hL c.φ c.isChart c.mem_source c.n c.W c.T c.hT
  have h4 := hasReducedCodim_iff_quotDim c (LinearMap.ker L) (g := ⟨0, A.X.PObj.submanifoldTangent (K.M a) (A.X.PObj.levelVal 1 x), ∅⟩) hLt 1
  rw [quotDim_ker_eq L _ h3, quotDim_reducedTangentFiber hX hys c] at h4
  exact ⟨fun h => h4.1 h.2, fun h => ⟨hy, h4.2 h⟩⟩

end SBLocalization

end Polyfold
