import Polyfold.Examples.ConstantFormClosed
import Polyfold.Chapter9.HalfCircleWitness

/-!
# Oriented branched subgroupoids over an open part

HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 9.1.2, 9.3.2 and 9.3.6, Theorem 9.5.17; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 15, 16.

Let `V` be an open saturated set of objects of an ep-groupoid `X`, and let `Θ` and `T` be functions on the objects of `X` of which only the values over `V` are used. For the spaces of buildings `V` is the part where the perturbation is defined
and where the orientations do not depend on the decorations of the punctures.

* **`TameOrientedOver X n V Θ T`**: over `V`, `Θ` is a functor with values `≥ 0` and `T` is natural, and every point of `V ∩ supp Θ` has an oriented tame structure of dimension `n` which describes `T`.
* `extT V Θ T`: the extension of `T` by zero outside `V ∩ supp Θ`.
* **`TameOrientedOver.isBranched`**, **`isCompactBranched`**, **`isOrientation`**, **`exists_represents`**: if `|V ∩ supp Θ|` is compact, then `1_V Θ` is a compact branched ep⁺-subgroupoid of `X`, oriented by `extT V Θ T`, tame and of dimension `n`.
* **`TameOrientedOver.stokes_dim1`**: Stokes' theorem for `1_V Θ`, `n = 1`; **`boundary_one`**: the sum over the boundary points of `1_V Θ` is zero.
* `tameOrientedOver_of_global`: an oriented tame branched ep⁺-subgroupoid of `X` gives such data over every open saturated set; `congr`: only the values over `V` are used; `exists_tameOrientedOver`: an example.

So a theorem for oriented branched subgroupoids of `X` can be applied to a part of `X` without a restriction of `X` to this part.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace

noncomputable section

universe u

namespace Polyfold.EpGroupoid

open MPolyfold

variable {Obj Mor : Type u} [TopologicalSpace Obj] [T2Space Obj] [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor] {X : EpGroupoid Obj Mor}

/-! ## 1. Structures for functions which agree near a point -/

section Congr

variable {n : ℕ} {Θ Θ' : Obj → ℚ} {x : Obj}

/-- An oriented tame structure of `Θ` is one of `Θ'` if `Θ' = Θ` on its domain. -/
def OrientedTameStructure.congrTheta (C : X.OrientedTameStructure n Θ x) (h : ∀ y ∈ C.U, Θ' y = Θ y) : X.OrientedTameStructure n Θ' x where
  U := C.U
  isOpen_U := C.isOpen_U
  mem_U := C.mem_U
  ι := C.ι
  M := C.M
  subset_U := C.subset_U
  isSmoothSubmanifold := C.isSmoothSubmanifold
  mem_M := C.mem_M
  isProperMap := C.isProperMap
  σ := C.σ
  σ_pos := C.σ_pos
  eq_sum y hy := (h y hy).trans (C.eq_sum y hy)
  rep := C.rep
  U_eq := C.U_eq
  hasPropernessProperty := C.hasPropernessProperty
  hasTameInducedStructure := C.hasTameInducedStructure
  isSubmanifoldOfDim := C.isSubmanifoldOfDim
  orient := C.orient

theorem OrientedTameStructure.orientedSum_congrTheta (C : X.OrientedTameStructure n Θ x) (h : ∀ y ∈ C.U, Θ' y = Θ y) (y : Obj) : (C.congrTheta h).toOriented.orientedSum y = C.toOriented.orientedSum y := rfl

end Congr

/-! ## 2. Data over an open set -/

variable (X) in
/-- **An oriented tame branched ep⁺-subgroupoid of dimension `n` over the open saturated set `V`**: the conditions of Definitions 9.1.2, 9.3.2 and 9.3.6, at the points of `V` only. Of `Θ` and `T` only the values over `V` are used. -/
structure TameOrientedOver (n : ℕ) (V : Set Obj) (Θ : Obj → ℚ) (T : Obj → X.PObj.OrTangent →₀ ℚ) : Prop where
  isOpen : IsOpen V
  saturated : X.IsSaturated V
  nonneg : ∀ x ∈ V, 0 ≤ Θ x
  functorial : ∀ φ : Mor, X.src φ ∈ V → Θ (X.src φ) = Θ (X.tgt φ)
  natural : ∀ φ : Mor, X.src φ ∈ V → 0 < Θ (X.src φ) → X.grHatPush φ (T (X.src φ)) = T (X.tgt φ)
  tame : ∀ x ∈ V, 0 < Θ x → ∃ C : X.OrientedTameStructure n Θ x, C.Represents T

/-- The extension of `T` by zero outside `V ∩ supp Θ`. -/
def extT (V : Set Obj) (Θ : Obj → ℚ) (T : Obj → X.PObj.OrTangent →₀ ℚ) : Obj → X.PObj.OrTangent →₀ ℚ := (V ∩ supp Θ).indicator T

variable {n : ℕ} {V : Set Obj} {Θ : Obj → ℚ} {T : Obj → X.PObj.OrTangent →₀ ℚ}

theorem supp_indicator : supp (V.indicator Θ) = V ∩ supp Θ := by
  ext x
  by_cases h : x ∈ V <;> simp [supp, h]

namespace TameOrientedOver

variable (h : X.TameOrientedOver n V Θ T)
include h

/-- **Only the values over `V` are used.** -/
theorem congr {Θ' : Obj → ℚ} {T' : Obj → X.PObj.OrTangent →₀ ℚ} (hΘ : ∀ x ∈ V, Θ' x = Θ x) (hT : ∀ x ∈ V, T' x = T x) : X.TameOrientedOver n V Θ' T' where
  isOpen := h.isOpen
  saturated := h.saturated
  nonneg x hx := (h.nonneg x hx).trans_eq (hΘ x hx).symm
  functorial φ hφ := by rw [hΘ _ hφ, hΘ _ (X.isSaturated_iff.1 h.saturated φ hφ), h.functorial φ hφ]
  natural φ hφ h0 := by rw [hT _ hφ, hT _ (X.isSaturated_iff.1 h.saturated φ hφ), h.natural φ hφ (h0.trans_eq (hΘ _ hφ))]
  tame x hx h0 := by
    obtain ⟨C₀, hC₀⟩ := h.tame x hx (h0.trans_eq (hΘ x hx))
    obtain ⟨C, hC, hCV, -⟩ := C₀.exists_restrict_open hC₀ h.isOpen hx
    exact ⟨C.congrTheta fun y hy => hΘ y (hCV hy), fun y hy hys => (hT y (hCV hy)).trans (hC y hy hys)⟩

/-- The data can be restricted to a smaller open saturated set. -/
theorem mono {W : Set Obj} (hW : IsOpen W) (hs : X.IsSaturated W) (hWV : W ⊆ V) : X.TameOrientedOver n W Θ T where
  isOpen := hW
  saturated := hs
  nonneg x hx := h.nonneg x (hWV hx)
  functorial φ hφ := h.functorial φ (hWV hφ)
  natural φ hφ := h.natural φ (hWV hφ)
  tame x hx := h.tame x (hWV hx)

/-- The points of the support in `V` are smooth. -/
theorem support {x : Obj} (hx : x ∈ V) (h0 : 0 < Θ x) : x ∈ X.PObj.smoothSet := by
  obtain ⟨C, -⟩ := h.tame x hx h0
  obtain ⟨i, hi⟩ := (LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure C.mem_U).1 h0
  exact (C.isSmoothSubmanifold i).subset_smoothSet hi

theorem tgt_mem_iff (φ : Mor) : X.tgt φ ∈ V ↔ X.src φ ∈ V := by
  refine ⟨fun h1 => ?_, X.isSaturated_iff.1 h.saturated φ⟩
  have h2 := X.isSaturated_iff.1 h.saturated (X.inv φ)
  rw [X.src_inv, X.tgt_inv] at h2
  exact h2 h1

theorem isFunctorial : X.IsFunctorial (V.indicator Θ) := fun φ => by
  by_cases h1 : X.src φ ∈ V
  · rw [indicator_of_mem h1, indicator_of_mem ((h.tgt_mem_iff φ).2 h1), h.functorial φ h1]
  · rw [indicator_of_notMem h1, indicator_of_notMem fun h2 => h1 ((h.tgt_mem_iff φ).1 h2)]

/-- **Oriented tame structures of `1_V Θ`.** -/
theorem exists_represents (x : Obj) (hx : x ∈ supp (V.indicator Θ)) : ∃ C : X.OrientedTameStructure n (V.indicator Θ) x, C.Represents (extT V Θ T) := by
  rw [supp_indicator] at hx
  obtain ⟨C₀, hC₀⟩ := h.tame x hx.1 hx.2
  obtain ⟨C, hC, hCV, -⟩ := C₀.exists_restrict_open hC₀ h.isOpen hx.1
  refine ⟨C.congrTheta fun y hy => indicator_of_mem (hCV hy) Θ, fun y hy hys => ?_⟩
  rw [C.orientedSum_congrTheta]
  by_cases hyΘ : y ∈ supp Θ
  · rw [extT, indicator_of_mem (s := V ∩ supp Θ) ⟨hCV hy, hyΘ⟩]
    exact hC y hy hys
  · rw [extT, indicator_of_notMem fun h1 => hyΘ h1.2, C.orientedSum_eq_sum_ite]
    refine (Finset.sum_eq_zero fun i _ => if_neg fun h1 => hyΘ ?_).symm
    exact (LocalBranchingStructure.mem_supp_iff C.toLocalBranchingStructure hy).2 (Exists.intro i h1)

theorem isCompactBranched (hc : IsCompact (X.π '' (V ∩ supp Θ))) : X.IsCompactBranched (V.indicator Θ) := by
  rw [IsCompactBranched, orbitSupp, supp_indicator]
  exact hc

/-- **`1_V Θ` is a branched ep⁺-subgroupoid of `X`.** -/
theorem isBranched (hc : IsCompact (X.π '' (V ∩ supp Θ))) : X.IsBranchedEpSubgroupoid (V.indicator Θ) where
  nonneg x := indicator_nonneg h.nonneg x
  isFunctorial := h.isFunctorial
  support_subset x hx := by
    rw [supp_indicator] at hx
    exact h.support hx.1 hx.2
  paracompactSpace_orbitSupp := by
    have h1 : CompactSpace (X.orbitSupp (V.indicator Θ)) := isCompact_iff_compactSpace.1 (h.isCompactBranched hc)
    infer_instance
  localBranching x hx := ⟨(h.exists_represents x hx).choose.toLocalBranchingStructure⟩

/-- **The extension of `T` by zero is an orientation of `1_V Θ`** (Definition 9.3.2). -/
theorem isOrientation : X.IsOrientation (V.indicator Θ) (extT V Θ T) := by
  have h0 : ∀ x, x ∉ supp (V.indicator Θ) → extT V Θ T x = 0 := fun x hx => by
    rw [supp_indicator] at hx
    exact indicator_of_notMem hx T
  refine IsOrientation.mk' (hasIndependentTangentSums (X := X) _) (fun x hx => ?_) (fun φ hφ => ?_) (fun x _ hx => h0 x hx) fun x hx => ?_
  · by_cases hxs : x ∈ supp (V.indicator Θ)
    · obtain ⟨C, hC⟩ := h.exists_represents x hxs
      rw [hC x C.mem_U hx]
      exact C.toOriented.orientedSum_mem x
    · rw [h0 x hxs]
      exact ⟨fun _ => le_rfl, fun g hg => by simp at hg⟩
  · by_cases hs : X.src φ ∈ supp (V.indicator Θ)
    · have ht : X.tgt φ ∈ supp (V.indicator Θ) := by
        change 0 < V.indicator Θ (X.tgt φ)
        rw [← h.isFunctorial φ]
        exact hs
      rw [supp_indicator] at hs ht
      rw [extT, indicator_of_mem hs, indicator_of_mem ht]
      exact h.natural φ hs.1 hs.2
    · have ht : X.tgt φ ∉ supp (V.indicator Θ) := fun ht => hs (by
        change 0 < V.indicator Θ (X.src φ)
        rw [h.isFunctorial φ]
        exact ht)
      rw [h0 _ hs, h0 _ ht]
      exact Finsupp.mapDomain_zero
  · obtain ⟨C, hC⟩ := h.exists_represents x hx
    exact ⟨C.toOriented, hC⟩

end TameOrientedOver

/-- **An oriented tame branched ep⁺-subgroupoid of `X` gives data over every open saturated set.** -/
theorem tameOrientedOver_of_global (hV : IsOpen V) (hs : X.IsSaturated V) (hΘ : X.IsBranchedEpSubgroupoid Θ) (hT : X.IsOrientation Θ T) (hloc : ∀ x ∈ supp Θ, ∃ C : X.OrientedTameStructure n Θ x, C.Represents T) :
    X.TameOrientedOver n V Θ T where
  isOpen := hV
  saturated := hs
  nonneg x _ := hΘ.nonneg x
  functorial φ _ := hΘ.isFunctorial φ
  natural φ _ h0 := hT.natural φ (hΘ.support_subset h0)
  tame x _ hx := hloc x hx

end Polyfold.EpGroupoid

/-! ## 3. Stokes' theorem -/

namespace Polyfold.EP

open EpGroupoid

variable (A : EP.{u}) {V : Set A.Obj} {Θ : A.Obj → ℚ} {T : A.Obj → A.X.PObj.OrTangent →₀ ℚ}

/-- **Stokes' theorem over the open part `V`, in dimension one**: for data over `V` with `|V ∩ supp Θ|` compact, the integral of `dω` over `1_V Θ` is the boundary integral of `ω` (Theorem 9.5.17). -/
theorem _root_.Polyfold.EpGroupoid.TameOrientedOver.stokes_dim1 (h : A.X.TameOrientedOver (0 + 1) V Θ T) (hc : IsCompact (A.X.π '' (V ∩ supp Θ))) (ω : A.epFormsInfty 0) :
    (A.epFormsInftyEval (0 + 1)).tameBranchedIntegral (Nat.succ_pos 0) (h.isBranched hc) (h.isCompactBranched hc) h.isOrientation h.exists_represents (A.epFormsInftyD 0 ω) =
      A.boundaryBranchedMeasureDim1 (h.isBranched hc) (h.isCompactBranched hc) h.isOrientation h.exists_represents ω univ :=
  A.stokesWithoutPartitions_all.stokesDim1 _ _ _ _ ω

/-- **The sum over the boundary points of `1_V Θ` is zero**: the boundary integral of the constant function `1`. -/
theorem _root_.Polyfold.EpGroupoid.TameOrientedOver.boundary_one (h : A.X.TameOrientedOver (0 + 1) V Θ T) (hc : IsCompact (A.X.π '' (V ∩ supp Θ))) :
    A.boundaryBranchedMeasureDim1 (h.isBranched hc) (h.isCompactBranched hc) h.isOrientation h.exists_represents (A.constFormInfty 1) univ = 0 := by
  rw [← h.stokes_dim1 A hc, A.epFormsInftyD_constFormInfty]
  simp [FormEval.tameBranchedIntegral, FormEval.concreteBranchedIntegral, branchedIntegral]

end Polyfold.EP

/-! ## 4. An example -/

namespace Polyfold

open EpGroupoid HalfCircle

/-- **Example.** In the half plane there are an open set `V`, functions `Θ` and `T` which satisfy the conditions over `V` with a compact support and with boundary points of `1_V Θ`, but `Θ` is not a branched ep⁺-subgroupoid of the half plane: the half circle, with a negative
value of `Θ` at a point outside `V`. -/
theorem exists_tameOrientedOver : ∃ (V : Set AA.Obj) (Θ : AA.Obj → ℚ) (T : AA.Obj → AA.X.PObj.OrTangent →₀ ℚ), AA.X.TameOrientedOver (0 + 1) V Θ T ∧ IsCompact (AA.X.π '' (V ∩ supp Θ)) ∧
    (supp (AA.X.boundaryTheta (V.indicator Θ))).Nonempty ∧ ¬ AA.X.IsBranchedEpSubgroupoid Θ := by
  classical
  let x₀ : AA.Obj := ⟨0, fun _ => le_rfl⟩
  have hx₀ : x₀ ∉ arc := fun h => by
    change nsq (0 : E2 0) = 1 at h
    rw [nsq_eq] at h
    simp at h
  let Θ : AA.Obj → ℚ := Function.update thetaA x₀ (-1)
  have h1 : ∀ x ∈ ({x₀}ᶜ : Set AA.Obj), Θ x = thetaA x := fun x hx => Function.update_of_ne hx _ _
  have h2 : ({x₀}ᶜ : Set AA.Obj).indicator Θ = thetaA := by
    funext x
    by_cases hx : x = x₀
    · rw [indicator_of_notMem (by simpa using hx), hx]
      exact (if_neg hx₀).symm
    · rw [indicator_of_mem (by simpa using hx), h1 x (by simpa using hx)]
  have h3 := (tameOrientedOver_of_global (X := AA.X) (V := {x₀}ᶜ) isOpen_compl_singleton (GroupoidStr.isSaturated_trivial _) arc_isBranchedEpSubgroupoid arc_isOrientation arc_hloc).congr h1 fun _ _ => rfl
  refine ⟨{x₀}ᶜ, Θ, TA, h3, ?_, by rw [h2]; exact arc_boundary_nonempty, fun h => ?_⟩
  · rw [← supp_indicator, h2]
    exact arc_isCompactBranched
  · have h4 := h.nonneg x₀
    rw [show Θ x₀ = -1 from Function.update_self _ _ _] at h4
    norm_num at h4

end Polyfold
