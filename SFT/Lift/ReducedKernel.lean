import SFT.Lift.SignCount

/-!
# The kernels of the linearization in general position

Let `x` be a smooth object at which `(f, Λ)` is in general position (HWZ, *Polyfold and Fredholm Theory* (2021), Definition 15.3.5: the restrictions of the operators of `T(f, Λ)(x)` to the reduced tangent space `T^R_xX` are onto). Then for every operator `L` of the linearization
the codimension of `ker L ∩ T^R_xX` in `ker L` is the codimension of `T^R_xX` in `T_xX`, which is the degeneracy index `d_X(x)` for a tame `X` (Remark 2.5.9).

* `exists_reads_of_mem_support`: the operators of `T(f, Λ)(x)` are operators of `Lin(f, x)`;
* **`hasReducedCodim_linOr_iff`**: the reduced codimension of `(ker L, o(L))` is `d_X(x)`;
* `exists_linOr_of_mem_support`: the terms of the canonical orientation at `x` are the oriented kernels `(ker L, o(L))` of the operators `L` of `T(f, Λ)(x)`.
-/

universe u

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module

noncomputable section

namespace Polyfold

/-! ## 1. Codimensions -/

section QuotDim

variable {V V' W' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V'] [AddCommGroup W'] [Module ℝ W']

theorem quotDim_map_injective {e : V →ₗ[ℝ] V'} (he : Injective e) (K : Submodule ℝ V) (B : Submodule ℝ V') : quotDim (K.map e) B = quotDim K (B.comap e) := by
  let E : K ≃ₗ[ℝ] K.map e := Submodule.equivMapOfInjective e he K
  refine (LinearEquiv.finrank_eq (Submodule.Quotient.equiv ((B.comap e).comap K.subtype) (B.comap (K.map e).subtype) E ?_)).symm
  ext ⟨w, hw⟩
  obtain ⟨v, hv, rfl⟩ := hw
  constructor
  · rintro ⟨⟨v', hv'⟩, h1, h2⟩
    have h3 : e v' = e v := congrArg Subtype.val h2
    change e v ∈ B
    rw [← h3]
    exact h1
  · intro h
    exact ⟨⟨v, hv⟩, h, rfl⟩

theorem quotDim_inf_left (A B : Submodule ℝ V) : quotDim A (A ⊓ B) = quotDim A B := by
  refine quotDim_eq_of_comap ?_
  ext v
  exact ⟨fun h => h.2, fun h => ⟨v.2, h⟩⟩
where
  quotDim_eq_of_comap {A B B' : Submodule ℝ V} (h : B.comap A.subtype = B'.comap A.subtype) : quotDim A B = quotDim A B' := by
    unfold quotDim
    rw [h]

/-- If the restriction of `L` to `B` is onto, the codimension of `B` in the whole space is the codimension of `B ∩ ker L` in `ker L`. -/
theorem quotDim_ker_eq (L : V →ₗ[ℝ] W') (B : Submodule ℝ V) (h : Surjective (L.domRestrict B)) : quotDim (LinearMap.ker L) B = quotDim ⊤ B := by
  let F : LinearMap.ker L →ₗ[ℝ] (⊤ : Submodule ℝ V) := Submodule.inclusion le_top
  have hF : B.comap (LinearMap.ker L).subtype ≤ (B.comap (⊤ : Submodule ℝ V).subtype).comap F := fun v hv => hv
  refine LinearEquiv.finrank_eq (LinearEquiv.ofBijective (Submodule.mapQ (B.comap (LinearMap.ker L).subtype) (B.comap (⊤ : Submodule ℝ V).subtype) F hF) ⟨?_, ?_⟩)
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      intro hv
      rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hv
      exact (Submodule.Quotient.mk_eq_zero _).2 hv
  · intro q
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      obtain ⟨b, hb⟩ := h (L v.1)
      have hb' : L b.1 = L v.1 := hb
      refine ⟨Submodule.Quotient.mk ⟨v.1 - b.1, by rw [LinearMap.mem_ker, map_sub, hb', sub_self]⟩, ?_⟩
      rw [Submodule.mapQ_apply, Submodule.Quotient.eq]
      change v.1 - b.1 - v.1 ∈ B
      rw [sub_sub_cancel_left]
      exact B.neg_mem b.2

end QuotDim

/-! ## 2. The reduced tangent space of a tame M-polyfold -/

namespace MPolyfold

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {P : MPolyfold X} {x : P.Level 1}

theorem fiberCoord_injective {φ : MChart X} (hφ : P.IsChart φ) (hx : P.levelVal 1 x ∈ φ.source) : Injective (fiberCoord hφ hx) := fun _ _ h => (tangentFiberEquiv hφ hx).injective (Subtype.ext h)

/-- **The codimension of `T^R_xX` in `T_xX` is the degeneracy index**, for a tame `X` and a smooth `x`. -/
theorem quotDim_reducedTangentFiber (hP : P.IsTame) (hxs : P.levelVal 1 x ∈ P.smoothSet) (c : P.PresentedChart (P.levelVal 1 x)) :
    quotDim ⊤ (reducedTangentFiber c.isChart c.mem_source c.T) = P.degIndex (P.levelVal 1 x) := by
  obtain ⟨R, hR⟩ : ∃ R : ScRetraction c.φ.model.E c.φ.model.C, R.retract = c.φ.model.O := c.φ.model.isScRetract
  have hz := P.toBase_levelLift c.isChart c.mem_source (levelVal_mem x)
  rw [P.degIndex_eq_quotDim_of_isTame hP c.isChart R hR c.T c.hT c.mem_source hxs hz, reducedTangentSpaceWith, quotDim_inf_left, hz, reducedTangentFiber,
    ← quotDim_map_injective (fiberCoord_injective c.isChart c.mem_source)]
  refine quotDim_congr ?_ rfl
  have hzR : levelLift c.φ 1 (P.levelVal 1 x) ∈ c.φ.model.E.lvlSet R.retract 1 := by
    rw [ScBanach.mem_lvlSet, hz, hR]
    exact c.φ.mapsTo_model _ c.mem_source
  refine SetLike.coe_injective ?_
  rw [← tangentSpace_eq_coe_submodule R hzR, hR, ← coe_tangentFiberModel c.isChart c.mem_source]
  ext v
  constructor
  · rintro ⟨α, -, rfl⟩
    exact (tangentFiberEquiv c.isChart c.mem_source α).2
  · intro hv
    exact ⟨(tangentFiberEquiv c.isChart c.mem_source).symm ⟨v, hv⟩, trivial, congrArg Subtype.val ((tangentFiberEquiv c.isChart c.mem_source).apply_symm_apply ⟨v, hv⟩)⟩

/-- The reduced codimension of an oriented set with the vectors of a linear subspace `K` of `T_xX`. -/
theorem hasReducedCodim_iff_quotDim (c : P.PresentedChart (P.levelVal 1 x)) (K : Submodule ℝ (P.tangentFiber x)) {g : OrTangent P} (hg : g.carrier = Subtype.val '' (K : Set (P.tangentFiber x))) (ℓ : ℕ) :
    P.HasReducedCodim (P.levelVal 1 x) ℓ g ↔ quotDim K (reducedTangentFiber c.isChart c.mem_source c.T) = ℓ := by
  have hfib : ∀ α ∈ g.carrier, P.levelVal 1 (P.tangentProj α) = P.levelVal 1 x := by
    rw [hg]
    rintro _ ⟨α, -, rfl⟩
    exact congrArg _ α.2
  rw [hasReducedCodim_iff c hfib, reducedTangentFiber, ← quotDim_map_injective (fiberCoord_injective c.isChart c.mem_source)]
  have h1 : Submodule.span ℝ (c.vec '' g.carrier) = K.map (fiberCoord c.isChart c.mem_source) := by
    rw [hg, image_image, show (fun α : P.tangentFiber x => c.vec α.1) '' (K : Set (P.tangentFiber x)) = (K.map (fiberCoord c.isChart c.mem_source) : Set (c.φ.model.E 0)) from rfl, Submodule.span_eq]
  rw [h1]
  exact Iff.rfl

end MPolyfold

/-! ## 3. The operators of the linearization -/

namespace SBLocalization

open StrongBundle StrongRetr MPolyfold Linearization15 EpGroupoid

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}}

theorem Reads.surjective {p : ChartPoint A.B (A.X.PObj.levelVal 1 x)} {S : ↥p.T →L[ℝ] ↥p.K} (h : Reads p L S) (hL : Surjective L) : Surjective S := by
  intro k
  obtain ⟨w, hw⟩ : ∃ w : A.P ⁻¹' {A.X.PObj.levelVal 1 x}, (p.c (w : A.W)).2 = (k : p.c.F 0) := by
    have h1 := p.mem_K_of_mem k.2
    rw [p.toBase_z] at h1
    obtain ⟨w, hw⟩ := p.c.mem_range_fiberLin p.mem_source h1
    exact ⟨w, hw⟩
  obtain ⟨α, rfl⟩ := hL w
  exact ⟨⟨chartVec p.c.isChart α.1, chartVec_mem_T p (congrArg _ α.2)⟩, Subtype.ext ((h α _ rfl).trans hw)⟩

/-- **`ker L` read in a chart point.** -/
theorem Reads.mem_ker_iff {p : ChartPoint A.B (A.X.PObj.levelVal 1 x)} {S : ↥p.T →L[ℝ] ↥p.K} (h : Reads p L S) (α : A.X.PObj.tangentFiber x) :
    chartVec p.c.isChart α.1 ∈ (LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)).map (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0) ↔ L α = 0 := by
  let v : ↥p.T := ⟨chartVec p.c.isChart α.1, chartVec_mem_T p (congrArg _ α.2)⟩
  have h1 : L α = 0 ↔ S v = 0 := by
    rw [← (p.c.fiberLin_injective p.mem_source).eq_iff, map_zero, ← (Subtype.val_injective (p := (· ∈ p.K))).eq_iff]
    exact ⟨fun h2 => (h α v rfl).trans h2, fun h2 => (h α v rfl).symm.trans h2⟩
  rw [h1]
  constructor
  · rintro ⟨w, hw, hwv⟩
    have h2 : w = v := Subtype.ext hwv
    exact h2 ▸ hw
  · exact fun h2 => ⟨v, h2, rfl⟩

/-- **The carrier of `(ker L, o(L))` is `ker L`**, for `L ∈ Lin(f, x)` onto. -/
theorem linOr_carrier (hf : A.B.IsScFredholmSection f) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (o : Orx f hf (A.X.PObj.levelVal 1 x) hys) {p : ChartPoint A.B (A.X.PObj.levelVal 1 x)}
    {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f) (h : Reads p L S) (hL : Surjective L) : (linOr hf hys o L).carrier = Subtype.val '' (LinearMap.ker L : Set (A.X.PObj.tangentFiber x)) := by
  rw [linOr_eq hf hys o p hS h, linOrTangent, dif_pos (h.surjective hL)]
  ext α
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : A.X.PObj.tangentProj α = x := A.X.PObj.levelVal_injective 1 h1
    exact ⟨⟨α, h3⟩, (h.mem_ker_iff ⟨α, h3⟩).1 h2, rfl⟩
  · rintro ⟨α, hα, rfl⟩
    exact ⟨congrArg _ α.2, (h.mem_ker_iff α).2 hα⟩

/-- **The reduced codimension of `(ker L, o(L))` is the degeneracy index of `x`**, if the restriction of `L` to `T^R_xX` is onto. -/
theorem hasReducedCodim_linOr_iff (hX : A.X.PObj.IsTame) (hf : A.B.IsScFredholmSection f) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (o : Orx f hf (A.X.PObj.levelVal 1 x) hys)
    {p : ChartPoint A.B (A.X.PObj.levelVal 1 x)} {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f) (h : Reads p L S)
    (hred : ∀ (φ : MChart A.Obj) (hφ : A.X.PObj.IsChart φ) (hx : A.X.PObj.levelVal 1 x ∈ φ.source) (k : ℕ) (V : ScBanach) (T : ScIso φ.model.E ((ScBanach.const (Fin k → ℝ)).prod V)),
      φ.model.C = T 0 ⁻¹' quadrant k V 0 → Surjective (L.domRestrict (reducedTangentFiber hφ hx T))) (ℓ : ℕ) :
    A.X.PObj.HasReducedCodim (A.X.PObj.levelVal 1 x) ℓ (linOr hf hys o L) ↔ A.X.PObj.degIndex (A.X.PObj.levelVal 1 x) = ℓ := by
  obtain ⟨c⟩ := A.X.PObj.nonempty_presentedChart (A.X.PObj.levelVal 1 x)
  have h1 := hred c.φ c.isChart c.mem_source c.n c.W c.T c.hT
  have h2 : Surjective L := fun w => let ⟨b, hb⟩ := h1 w; ⟨b.1, hb⟩
  rw [hasReducedCodim_iff_quotDim c (LinearMap.ker L) (linOr_carrier hf hys o hS h h2), quotDim_ker_eq L _ h1, quotDim_reducedTangentFiber hX hys c]

open Classical in
/-- **The operators of `T(f, Λ)(x)` are operators of `Lin(f, x)`.** -/
theorem exists_reads_of_mem_support {Λ : A.W → ℚ≥0} (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) {x₀ : A.Obj} (K : KernelBranching A f Λ x₀)
    (hyU : A.X.PObj.levelVal 1 x ∈ K.U) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hL : L ∈ (linearization f Λ x).support) : ∃ (p : ChartPoint A.B (A.X.PObj.levelVal 1 x)) (S : ↥p.T →L[ℝ] ↥p.K), S ∈ p.linSet f ∧ Reads p L S := by
  have hyO := K.U_subset hyU
  have hc := K.isChart_chart (A.X.PObj.levelVal 1 x)
  have hyc := K.mem_chart hyO
  have hsub := K.chart_subset (A.X.PObj.levelVal 1 x)
  set c := K.chart (A.X.PObj.levelVal 1 x) with hcdef
  rw [linearization_eq hF ⟨K.O, K.isOpen_O, _, K.sAll, K.σAll, K.isLocalRep, c, hc, hsub, hyc⟩] at hL
  change L ∈ (linSumIntr c hyc f K.sAll K.σAll).support at hL
  unfold linSumIntr linSumModelMap at hL
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hL)
  have hcond : c.principal (K.sAll j) (c.φ.model.E.toBase 1 (levelLift c.φ 1 (A.X.PObj.levelVal 1 x))) = c.principal f (c.φ.model.E.toBase 1 (levelLift c.φ 1 (A.X.PObj.levelVal 1 x))) ↔
      K.sAll j (A.X.PObj.levelVal 1 x) = f (A.X.PObj.levelVal 1 x) := by
    rw [A.X.PObj.toBase_levelLift c.isChart hyc (levelVal_mem x)]
    exact principal_eq_iff hF.2.isScSmooth.1 (K.isLocalRep.2.1 j).1 hsub hyc
  split_ifs at hj with h
  · have h1 := Finset.mem_singleton.1 (Finsupp.support_single_subset hj)
    have h2 := (hcond.1 h).symm
    subst h1
    exact ⟨chartPtOf c hc hyc hys, _, subOp_mem_linSet hF.2 K.isOpen_O (K.isLocalRep.2.1 j) _ hsub h2 hys hsec, reads_toIntr hF.2.isScSmooth (K.isLocalRep.2.1 j) hc hsub hyc hys h2⟩
  · simp at hj

open Classical in
/-- **The terms of the canonical orientation at `x` are the oriented kernels of the operators of `T(f, Λ)(x)`.** -/
theorem exists_linOr_of_mem_support {Λ : A.W → ℚ≥0} (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough) (o : ∀ y (hy : y ∈ A.X.PObj.smoothSet), Orx f hF.2 y hy)
    {x₀ : A.Obj} (K : KernelBranching A f Λ x₀) (hyU : A.X.PObj.levelVal 1 x ∈ K.U) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) {g : A.X.PObj.OrTangent}
    (hg : g ∈ (canonicalOrientation Λ hF.2 hsec o (A.X.PObj.levelVal 1 x)).support) : ∃ L ∈ (linearization f Λ x).support, linOr hF.2 hys (o _ hys) L = g := by
  by_contra h
  push Not at h
  have h1 := canonicalOrientation_sum_eq hF hsec o K hyU hys fun g' => if g' = g then 1 else 0
  have h2 : ((linearization f Λ x).sum fun L q => (q : ℚ) * if linOr hF.2 hys (o _ hys) L = g then (1 : ℚ) else 0) = 0 :=
    Finset.sum_eq_zero fun L hL => (congrArg (fun t : ℚ => (((linearization f Λ x) L : ℚ≥0) : ℚ) * t) (if_neg (h L hL))).trans (mul_zero _)
  rw [h2, Finsupp.sum, Finset.sum_eq_single g (fun g' _ hne => by rw [if_neg hne, mul_zero]) fun h => absurd hg h, if_pos rfl, mul_one] at h1
  exact Finsupp.mem_support_iff.1 hg h1

end SBLocalization

end Polyfold
