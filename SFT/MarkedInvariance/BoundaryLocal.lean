import SFT.Marked.StokesOver
import SFT.Marked.PerturbationOver

/-!
# The boundary measure depends only on the data near a point

HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 9.2.16, 9.5.14, 15.4.2 and Theorem 9.5.15.

Two perturbations which agree near a point have the same solutions there, with the same orientations, and the boundary measures of the solutions agree near the point.

* `KernelBranching.congrNear`: a local branching structure described by kernels, for a multisection `Λ'` which agrees with `Λ` near the point. **`canonicalOrientation_congr_near`**: the canonical orientation at a point depends on `Λ` only near this point.
* `boundaryTheta_congr_near`: the same for the weights of the boundary.
* **`TameOrientedOver.exists_boundaryMeasure_congr`**: if the data `(V, Θ, T)` and `(V', Θ', T')` agree near `x`, a Borel set of one boundary near `x` is a Borel set of the other one, and the boundary measures of a form agree on it.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Topology TopologicalSpace MeasureTheory

noncomputable section

universe u

namespace Polyfold

open EpGroupoid MPolyfold

/-! ## 1. The canonical orientation -/

namespace SBLocalization

open StrongBundle StrongRetr Linearization15 SEP

variable {A : SEP.{u}} {f : A.Obj → A.W} {Λ Λ' : A.W → ℚ≥0} {x : A.Obj}

/-- **A local branching structure described by kernels, on a smaller neighbourhood, for a multisection which agrees with `Λ` there.** -/
def KernelBranching.congrNear (K : KernelBranching A f Λ x) (hPf : ∀ z, A.P (f z) = z) {O₁ : Set A.Obj} (hO : IsOpen O₁) (hOK : O₁ ⊆ K.O) (he : ∀ w, A.P w ∈ O₁ → Λ' w = Λ w) (Rn : A.X.NaturalRep x) (hR : Rn.U ⊆ K.U) (hRO : Rn.U ⊆ O₁) :
    KernelBranching A f Λ' x where
  U := Rn.U
  isOpen_U := Rn.isOpen_U
  mem_U := Rn.mem_U
  ι := K.ι
  M i := K.M i ∩ Rn.U
  subset_U := (K.toLocalBranchingStructure.restrict Rn.isOpen_U Rn.mem_U hR).subset_U
  isSmoothSubmanifold := (K.toLocalBranchingStructure.restrict Rn.isOpen_U Rn.mem_U hR).isSmoothSubmanifold
  mem_M := (K.toLocalBranchingStructure.restrict Rn.isOpen_U Rn.mem_U hR).mem_M
  isProperMap := (K.toLocalBranchingStructure.restrict Rn.isOpen_U Rn.mem_U hR).isProperMap
  σ := K.σ
  σ_pos := K.σ_pos
  eq_sum y hy := by
    refine Eq.trans ?_ ((K.toLocalBranchingStructure.restrict Rn.isOpen_U Rn.mem_U hR).eq_sum y hy)
    change ((Λ' (f y) : ℚ≥0) : ℚ) = ((Λ (f y) : ℚ≥0) : ℚ)
    rw [he _ ((hPf y).symm ▸ hRO hy)]
  rep := Rn
  U_eq := rfl
  hasPropernessProperty := K.hasPropernessProperty.mono Rn.isOpen_U hR
  hasTameInducedStructure i := MPolyfold.HasTameInducedStructure.inter_isOpen (K.isSmoothSubmanifold i) (K.hasTameInducedStructure i) Rn.isOpen_U
  dim := K.dim
  isSubmanifoldOfDim i := (K.isSubmanifoldOfDim i).inter_isOpen Rn.isOpen_U
  O := O₁
  isOpen_O := hO
  U_subset := hRO
  k := K.k
  sAll := K.sAll
  σAll := K.σAll
  isLocalRep :=
    have h := K.isLocalRep.mono hO hOK
    ⟨h.1, h.2.1, h.2.2.1, fun w hw => (he w hw).trans (h.2.2.2 w hw)⟩
  idx := K.idx
  idx_injective := K.idx_injective
  σ_eq := K.σ_eq
  mem_range j z hz h := K.mem_range j z (hR hz) h
  M_eq := (K.restrictRep Rn hR).M_eq
  smooth i y hy := K.smooth i y hy.1
  tangent_eq i y hy c hc hsub := (K.restrictRep Rn hR).tangent_eq i y hy c hc (hsub.trans hOK)
  onto i y hy c hc hsub := K.onto i y hy.1 c hc (hsub.trans hOK)

/-- **The canonical orientation at a point depends on `Λ` only near the point.** -/
theorem canonicalOrientation_congr_near (hf : A.B.IsScFredholmSection f) (hPf : ∀ z, A.P (f z) = z) (hsec : A.B.HasScPlusSectionsThrough) (o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hf y hy) (hK : Nonempty (KernelBranching A f Λ x)) (hx : x ∈ A.X.PObj.smoothSet) (he : EqNear Λ' Λ x) :
    canonicalOrientation Λ' hf hsec o x = canonicalOrientation Λ hf hsec o x := by
  obtain ⟨K⟩ := hK
  obtain ⟨O', hO', hxO', he⟩ := he
  have hxK : x ∈ K.O := K.U_subset K.mem_U
  obtain ⟨Rn, hRn, -⟩ := exists_naturalRep_shrink A.X K.rep (hO'.inter K.isOpen_O) ⟨hxO', hxK⟩
  have hR : Rn.U ⊆ K.U := fun y hy => K.U_eq ▸ (hRn hy).2
  have hRO : Rn.U ⊆ O' ∩ K.O := fun y hy => (hRn hy).1
  let K₁ : KernelBranching A f Λ x := K.congrNear hPf (hO'.inter K.isOpen_O) inter_subset_right (fun _ _ => rfl) Rn hR hRO
  let K₂ : KernelBranching A f Λ' x := K.congrNear hPf (hO'.inter K.isOpen_O) inter_subset_right (fun w hw => he w hw.1) Rn hR hRO
  rw [canonicalOrientation_eq (canonIndependent Λ' hf hsec o) K₂ Rn.mem_U hx, canonicalOrientation_eq (canonIndependent Λ hf hsec o) K₁ Rn.mem_U hx]
  rfl

end SBLocalization

/-! ## 2. The boundary -/

namespace EP

variable {A : EP.{u}} {m : ℕ} {V V' : Set A.Obj} {Θ Θ' : A.Obj → ℚ} {T T' : A.Obj → A.X.PObj.OrTangent →₀ ℚ}

open Classical in
/-- **The weights of the boundary depend only on the function near the point.** -/
theorem boundaryTheta_congr_near {Θ₁ Θ₂ : A.Obj → ℚ} {x : A.Obj} (B : A.X.LocalBranchingStructure Θ₁ x) (B' : A.X.LocalBranchingStructure Θ₂ x) (hU : B'.U = B.U) (e : B'.ι ≃ B.ι) (hM : ∀ i, B'.M i = B.M (e i)) (hσ : ∀ i, B'.σ i = B.σ (e i)) {y : A.Obj} (hy : y ∈ B.U) :
    A.X.boundaryTheta Θ₂ y = A.X.boundaryTheta Θ₁ y := by
  rw [A.X.boundaryTheta_eq (hasIndependentTangentSums _) B hy, A.X.boundaryTheta_eq (hasIndependentTangentSums _) B' (hU ▸ hy), Finset.sum_filter, Finset.sum_filter]
  exact Fintype.sum_equiv e _ _ fun i => by rw [hM, hσ]

variable (h : A.X.TameOrientedOver (m + 1) V Θ T) (h' : A.X.TameOrientedOver (m + 1) V' Θ' T') (hm : 0 < m) (hc : IsCompact (A.X.π '' (V ∩ supp Θ))) (hc' : IsCompact (A.X.π '' (V' ∩ supp Θ')))

/-- **The boundary measure depends only on the data near a point.** Let the data `(V, Θ, T)` and `(V', Θ', T')` agree on the open set `O ∋ x`, where `x` is a boundary point of both. Then there is a neighbourhood `U` of `x` on which the weights of the two boundaries agree, with the following property. Let `K` be a subset of the boundary for `Θ` and `K'` the same subset of the boundary for `Θ'`, all of whose points lie over `U`. If `K'` is a Borel set, `K` is a Borel set, and the boundary measures of `ω` agree. -/
theorem exists_boundaryMeasure_congr (ω : A.epFormsInfty m) {x : A.Obj} {O : Set A.Obj} (hO : IsOpen O) (hxO : x ∈ O) (hΘ : ∀ y ∈ O, V'.indicator Θ' y = V.indicator Θ y) (hT : ∀ y ∈ O, y ∈ A.X.PObj.smoothSet → extT V' Θ' T' y = extT V Θ T y)
    (hx : x ∈ supp (A.X.boundaryTheta (V.indicator Θ))) :
    ∃ U : Set A.Obj, IsOpen U ∧ x ∈ U ∧ U ⊆ O ∧ (∀ y ∈ U, A.X.boundaryTheta (V'.indicator Θ') y = A.X.boundaryTheta (V.indicator Θ) y) ∧ ∀ (K : Set (A.bdOver V Θ)) (K' : Set (A.bdOver V' Θ')), Subtype.val '' K = Subtype.val '' K' → Subtype.val '' K ⊆ A.X.π '' U → MeasurableSet[borel (A.bdOver V' Θ')] K' →
      MeasurableSet[borel (A.bdOver V Θ)] K ∧ h.boundaryMeasure A hm hc ω K = h'.boundaryMeasure A hm hc' ω K' := by
  classical
  have hxs : x ∈ supp (V.indicator Θ) := (supp_boundaryTheta_subset _ hx).2
  obtain ⟨C₀, hC₀⟩ := h.exists_represents x hxs
  obtain ⟨C, hC, hCO, -⟩ := C₀.exists_restrict_open hC₀ hO hxO
  let C' : A.X.OrientedTameStructure (m + 1) (V'.indicator Θ') x := C.congrTheta fun y hy => hΘ y (hCO hy)
  have hC' : C'.Represents (extT V' Θ' T') := fun y hy hys => (hT y (hCO hy) hys).trans (hC y hy hys)
  have hbd : ∀ y ∈ C.U, A.X.boundaryTheta (V'.indicator Θ') y = A.X.boundaryTheta (V.indicator Θ) y := fun y hy =>
    boundaryTheta_congr_near C.toLocalBranchingStructure C'.toLocalBranchingStructure rfl (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) hy
  have hx' : x ∈ supp (A.X.boundaryTheta (V'.indicator Θ')) := by
    change (0 : ℚ) < _
    rw [hbd x C.mem_U]; exact hx
  refine ⟨C.U, C.isOpen_U, C.mem_U, hCO, hbd, fun K K' hKK hKU mK' => ?_⟩
  have mK : MeasurableSet[borel (A.bdOver V Θ)] K := by
    let _ : MeasurableSpace A.X.OrbitSpace := borel _
    have _ : BorelSpace A.X.OrbitSpace := ⟨rfl⟩
    have b1 : ∀ s : Set A.X.OrbitSpace, borel s = MeasurableSpace.comap Subtype.val (borel A.X.OrbitSpace) := fun s => borel_comap
    rw [b1] at mK' ⊢
    obtain ⟨D, mD, rfl⟩ := mK'
    refine ⟨D ∩ A.X.π '' C.U, mD.inter (A.X.proposition_7_1_8 _ C.isOpen_U).measurableSet, ?_⟩
    ext q
    constructor
    · rintro ⟨hqD, y, hy, hyq⟩
      obtain ⟨z, hz, hzq⟩ := q.2
      have hq' : q.1 ∈ A.bdOver V' Θ' := by
        have h1 : 0 < A.X.boundaryTheta (V.indicator Θ) y := by
          obtain ⟨φ, h1, h2⟩ := A.X.π_eq_π_iff.1 (hyq.trans hzq.symm)
          have h3 := A.X.isFunctorial_boundaryTheta (h.isBranched hc) (hasIndependentTangentSums _) φ
          rw [h1, h2] at h3
          have h4 : (0 : ℚ) < A.X.boundaryTheta (V.indicator Θ) z := hz
          first | exact h3 ▸ h4 | exact h3.symm ▸ h4
        exact ⟨y, (h1.trans_eq (hbd y hy).symm : (0 : ℚ) < _), hyq⟩
      have h2 : q.1 ∈ Subtype.val '' (Subtype.val ⁻¹' D : Set (A.bdOver V' Θ')) := ⟨⟨q.1, hq'⟩, hqD, rfl⟩
      rw [← hKK] at h2
      obtain ⟨q', hq1, hq2⟩ := h2
      rwa [← Subtype.ext hq2]
    · intro hq
      have h1 : q.1 ∈ Subtype.val '' K := ⟨q, hq, rfl⟩
      refine ⟨?_, hKU h1⟩
      rw [hKK] at h1
      obtain ⟨q', hq1, hq2⟩ := h1
      exact hq2 ▸ hq1
  refine ⟨mK, ?_⟩
  rw [h.boundaryMeasure_eq_sum A hm hc ω hx C hC (borel_le_lebesgueSigmaBoundaryH _ _ _ mK) hKU, h'.boundaryMeasure_eq_sum A hm hc' ω hx' C' hC' (borel_le_lebesgueSigmaBoundaryH _ _ _ mK') (hKK ▸ hKU), hKK]
  rfl

end EP

end Polyfold
