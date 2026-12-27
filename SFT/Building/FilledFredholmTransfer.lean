import SFT.Building.FilledFredholmKer
import SFT.Filler.SectionGaugeBundle

/-!
# From the variables of the patching back to the parameters of the filled section

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 2.6.1 and 3.1.11.

`srcE` is an sc-diffeomorphism from the variables `(b, (c, x))` with the linear conditions onto `KSrc`, and with the shears `Sh_ϑ` of the forms it is covered by a strong bundle isomorphism.

* `isStrongBundleMap_of_action`: strong bundle maps `(u, y) ↦ (φ(u), j' B_{λ(u)} j y)`, for a linear action `B`.
* **`isConjugateToBasicGerm_kcen_of_filE`**: from the estimates on the core and on the necks, `v ↦ f(kcen + v) - f(kcen)` is conjugate to a basic germ on a neighbourhood of `0` in the partial quadrant.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open SFT.Fredholm hiding fillLvl
open SFT.Orbit hiding Tgt

noncomputable section

namespace SFT.Filler

open SFT BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}

/-! ## 1. Strong bundle maps -/

/-- **A strong bundle map** over an sc-smooth map `φ`: on the fibre over `u` it is `j' B_{λ(u)} j`, for a linear action `B` and an sc-smooth map `λ` to the parameters of the action. -/
theorem isStrongBundleMap_of_action {P P' F F' G : ScBanach} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {B : Λ → ScOperator G G} (hB : LinAction B) {Ct U : Set (P 0)} {U' : Set (P' 0)}
    (hU : IsRelOpenInQuadrant P Ct U) {φ : P 0 → P' 0} (hφ : IsScSmooth (E := P) (F := P') U φ) (hm : MapsTo φ U U') {l : P 0 → Λ} (hl : IsScSmooth (E := P) (F := ScBanach.const Λ) U l) (j : ScOperator F G) (j' : ScOperator G F') :
    IsStrongBundleMap (E := P) (F := F) (E' := P') (F' := F') U U' fun q => (φ q.1, j' 0 (B (l q.1) 0 (j 0 q.2))) where
  mapsTo p hp := ⟨hm hp.1, mem_univ _⟩
  fst_independent _ _ _ _ := rfl
  fiber_linear u _ := ⟨fun a b => by simp only [map_add], fun c a => by simp only [map_smul]⟩
  preserves_filtration m k _ u hu hum y hy := by
    obtain ⟨v, rfl⟩ := hum
    obtain ⟨k', rfl⟩ := hy
    refine ⟨⟨levelMap (E := P) (F := P') φ m v, (hφ 1).isSc0.toBase_levelMap hu⟩, ⟨j' k (B (l (P.toBase m v)) k (j k k')), ?_⟩⟩
    rw [j'.toBase_comm, (B _).toBase_comm, j.toBase_comm]
  isScSmooth_zero := by
    have hd := (hU.prod_univ F).isScDomain
    have h1 := (ScBanach.fstOp P F).isScSmooth hd
    have h2 := (j.comp (ScBanach.sndOp P F)).isScSmooth hd
    have h3 := IsScSmooth.comp hd hU.isScDomain hφ h1 fun p hp => hp.1
    have h4 := isScSmooth_family_comp hd isOpen_univ hB.fam (IsScSmooth.comp hd hU.isScDomain hl h1 fun p hp => hp.1) h2 fun _ _ => mem_univ _
    exact h3.scPair hd (IsScSmooth.comp hd (isScDomain_univ _) (j'.isScSmooth (isScDomain_univ _)) h4 fun _ _ => mem_univ _)
  isScSmooth_one := by
    have hd := (hU.prod_univ F.shift).isScDomain
    have h1 := (ScBanach.fstOp P F.shift).isScSmooth hd
    have h2 := (j.shift.comp (ScBanach.sndOp P F.shift)).isScSmooth hd
    have h3 := IsScSmooth.comp hd hU.isScDomain hφ h1 fun p hp => hp.1
    have h4 := isScSmooth_family_comp hd isOpen_univ (fun n => (hB.fam n).shift) (IsScSmooth.comp hd hU.isScDomain hl h1 fun p hp => hp.1) h2 fun _ _ => mem_univ _
    refine (h3.scPair hd (IsScSmooth.comp hd (isScDomain_univ _) (j'.shift.isScSmooth (isScDomain_univ _)) h4 fun _ _ => mem_univ _)).congr hd fun p _ => ?_
    refine Prod.ext rfl ?_
    symm
    change Function.invFun (F'.toBase 1) (j' 0 (B (l p.1) 0 (j 0 (F.toBase 1 p.2)))) = j' 1 (B (l p.1) 1 (j 1 p.2))
    rw [← j.toBase_comm, ← (B (l p.1)).toBase_comm, ← j'.toBase_comm]
    exact Function.leftInverse_invFun (F'.toBase_injective 1) _

/-! ## 2. The transfer -/

variable {𝒯 : ∀ j : Pr X.B, NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))}
  (M : ∀ j, NeckMaps (mapBundle 𝒜 h).isMatched_free ((pairSystem (h := h) 𝒯).𝒯 j) (ℓ := 2) le_rfl ((pairSystem (h := h) 𝒯).h0 j) ((pairSystem (h := h) 𝒯).hmono j)) {χ : Pr X.B → ℝ → ℝ} {x₀ : ∀ m, secF 𝒜 h m}
  {Φ : ScOperator (SecSp 𝒜 h) (kerSp X 𝒜 h)} (hx₀ : ∀ m, (secFS 𝒜 h).incl m (x₀ (m + 1)) = x₀ m) (hχ : ∀ j, IsNeckProfile ((pairSystem (h := h) 𝒯).𝒯 j).s₀ (χ j)) (hΦ : ∀ k, Φ 0 (kerIncl X 𝒜 h 0 k) = k)

include hΦ hχ in
/-- The centre has the variables `0`. -/
theorem srcE_zero (C : SecCoord X 𝒜 h) : srcE M χ x₀ Φ 0 = kcen X 𝒜 h := by
  have h1 := srcE_line M (x₀ := x₀) hχ hΦ C 0 0
  rw [zero_smul, lineK_zero] at h1
  exact h1

variable (X 𝒜 h) in
/-- `v ↦ kcen + v` is sc-smooth. -/
theorem isScSmooth_kcenAdd (hc : kcen X 𝒜 h ∈ (KSrc X 𝒜 h).smooth) {U : Set ((KSrc X 𝒜 h) 0)} (hU : IsScDomain (KSrc X 𝒜 h) U) : IsScSmooth (E := KSrc X 𝒜 h) (F := KSrc X 𝒜 h) U fun v => kcen X 𝒜 h + v :=
  (isScSmooth_const_of_mem_smooth (G := KSrc X 𝒜 h) hU hc).add hU (isScSmooth_id hU)

set_option maxHeartbeats 1000000 in
include hΦ hχ hx₀ in
/-- **The transfer.** `i : E' → {(c, x)}` has the image `{conA = 0}` and the left inverse `r`. If the filled section of `f - f(kcen)` in the variables `(b, z)`, `z ∈ E'`, is conjugate to a basic germ, then so is `v ↦ f(kcen + v) - f(kcen)`. -/
theorem isConjugateToBasicGerm_kcen_of_filE (C : SecCoord X 𝒜 h) (hc : kcen X 𝒜 h ∈ (KSrc X 𝒜 h).smooth) {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} (hW : IsOpen W) (hcW : kcen X 𝒜 h ∈ W)
    {E' : ScBanach} (i : ScOperator E' (VarS 𝒜 h)) (r : ScOperator (VarS 𝒜 h) E') (hri : ∀ m x, r m (i m x) = x) (hi : ∀ x, x ∈ range (i 0) ↔ conA X 𝒜 h x = 0)
    {O : Set ((ScBanach.paramProd (PV X) E') 0)} (hO : IsOpen O) (h0O : (0 : (ScBanach.paramProd (PV X) E') 0) ∈ O)
    (H : IsConjugateToBasicGerm (withPar i 0 ⁻¹' domE M Φ χ x₀ W ∩ O) fun u => (filE M Φ χ x₀ f (withPar i 0 u) - filE M Φ χ x₀ (fun _ => f (kcen X 𝒜 h)) (withPar i 0 u)) - (filE M Φ χ x₀ f 0 - filE M Φ χ x₀ (fun _ => f (kcen X 𝒜 h)) 0)) :
    ∃ W₀ : Set ((KSrc X 𝒜 h) 0), IsOpen W₀ ∧ kcen X 𝒜 h ∈ W₀ ∧ W₀ ⊆ W ∧
      IsConjugateToBasicGerm (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h) fun v => f (kcen X 𝒜 h + v) - f (kcen X 𝒜 h) := by
  let prO : ScOperator (AllS 𝒜 h) (ScBanach.paramProd (PV X) E') := ⟨fun m => (ContinuousLinearMap.id ℝ (PV X)).prodMap (r m), fun m x => Prod.ext rfl (r.incl_comm m x.2)⟩
  let ψ₀ : (KSrc X 𝒜 h) 0 → (ScBanach.paramProd (PV X) E') 0 := fun p => prO 0 (invE M χ x₀ p)
  have hψs : IsScSmooth (E := KSrc X 𝒜 h) (F := ScBanach.paramProd (PV X) E') univ ψ₀ :=
    IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _) (prO.isScSmooth (isScDomain_univ _)) (isScSmooth_invE M hx₀ hχ) fun _ _ => mem_univ _
  -- the two maps are inverse to each other
  have e1 : ∀ u, conA X 𝒜 h (withPar i 0 u).2 = 0 := fun u => (hi _).1 ⟨u.2, rfl⟩
  have e2 : ∀ u, ψ₀ (srcE M χ x₀ Φ (withPar i 0 u)) = u := fun u => by
    change prO 0 (invE M χ x₀ _) = u
    rw [invE_srcE M hχ hΦ C (e1 u)]; exact Prod.ext rfl (hri 0 u.2)
  have e3 : ∀ p, withPar i 0 (ψ₀ p) = invE M χ x₀ p := fun p => by
    obtain ⟨z, hz⟩ := (hi _).2 (conA_invE M (x₀ := x₀) hχ C p)
    refine Prod.ext rfl ?_
    change i 0 (r 0 (invE M χ x₀ p).2) = _
    rw [← hz, hri]
  have e4 : ∀ p, srcE M χ x₀ Φ (withPar i 0 (ψ₀ p)) = p := fun p => by rw [e3, srcE_invE M hχ hΦ]
  have hz : srcE M χ x₀ Φ 0 = kcen X 𝒜 h := srcE_zero M hχ hΦ C
  have e5 : ψ₀ (kcen X 𝒜 h) = 0 := by rw [← hz, ← map_zero (withPar i 0)]; exact e2 0
  have hq : ∀ v, kcen X 𝒜 h + v ∈ kquad X 𝒜 h ↔ v ∈ kquad X 𝒜 h := fun v => forall_congr' fun m => by
    change 0 ≤ 0 + v.1.1 m ↔ 0 ≤ v.1.1 m
    rw [zero_add]
  let W₀ := W ∩ ψ₀ ⁻¹' O
  have hW₀ : IsOpen W₀ := hW.inter (hO.preimage (continuous_of_isScSmooth hψs))
  refine ⟨W₀, hW₀, ⟨hcW, by rw [mem_preimage, e5]; exact h0O⟩, inter_subset_left, ?_⟩
  set U := {v | kcen X 𝒜 h + v ∈ W₀} ∩ kquad X 𝒜 h with hUd
  have hU : IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) U := isRelOpen_kquad (hW₀.preimage (continuous_const.add continuous_id))
  have hU₁ : IsRelOpenInQuadrant (ScBanach.paramProd (PV X) E') (pvQ X ×ˢ univ) (withPar i 0 ⁻¹' domE M Φ χ x₀ W ∩ O) := by
    obtain ⟨G, hG, hGe⟩ := (isRelOpen_domE M Φ hx₀ hχ hW).relOpen
    refine ⟨isPartialQuadrant_pvQ.prod_univ _, (withPar i 0 ⁻¹' G) ∩ O, (hG.preimage (withPar i 0).continuous).inter hO, ?_⟩
    rw [hGe, preimage_inter, inter_right_comm]; rfl
  have m1 : MapsTo (fun v => ψ₀ (kcen X 𝒜 h + v)) U (withPar i 0 ⁻¹' domE M Φ χ x₀ W ∩ O) := fun v hv =>
    ⟨⟨by change srcE M χ x₀ Φ (withPar i 0 (ψ₀ _)) ∈ W; rw [e4]; exact hv.1.1, ⟨(hq v).2 hv.2, mem_univ _⟩⟩, hv.1.2⟩
  have m2 : MapsTo (fun u => srcE M χ x₀ Φ (withPar i 0 u) - kcen X 𝒜 h) (withPar i 0 ⁻¹' domE M Φ χ x₀ W ∩ O) U := fun u hu => by
    have h1 : kcen X 𝒜 h + (srcE M χ x₀ Φ (withPar i 0 u) - kcen X 𝒜 h) = srcE M χ x₀ Φ (withPar i 0 u) := add_sub_cancel _ _
    refine ⟨?_, (hq _).1 ?_⟩
    · change kcen X 𝒜 h + _ ∈ W₀
      rw [h1]; exact ⟨hu.1.1, by rw [mem_preimage, e2]; exact hu.2⟩
    · rw [h1]; exact hu.1.2.1
  let I : ScIso ((mapBundle 𝒜 h.free).sp 2 le_rfl) ((mapBundle 𝒜 h).sp 2 le_rfl) := (mapBundle 𝒜 h).formsFree le_rfl
  let S : (Pr X.B → ℝ) → ScOperator ((mapBundle 𝒜 h.free).sp 2 le_rfl) ((mapBundle 𝒜 h.free).sp 2 le_rfl) := (pairSystem (h := h) 𝒯).formShear M χ
  have hS : LinAction S := (pairSystem (h := h) 𝒯).linAction_formShear M hχ
  let lo : ScOperator (ScBanach.paramProd (PV X) E') (ScBanach.const (Pr X.B → ℝ)) :=
    (cOp (thL (X := X) (𝒜 := 𝒜) (h := h))).comp ((ScBanach.fstOp (ScBanach.const (CV X 𝒜 h)) (secFS 𝒜 h)).comp (i.comp ⟨fun m => ContinuousLinearMap.snd ℝ (PV X) (E' m), fun _ _ => rfl⟩))
  have hφ₁ : IsScSmooth (E := KSrc X 𝒜 h) (F := ScBanach.paramProd (PV X) E') U fun v => ψ₀ (kcen X 𝒜 h + v) := IsScSmooth.comp (g := ψ₀) hU.isScDomain (isScDomain_univ _) hψs (isScSmooth_kcenAdd X 𝒜 h hc hU.isScDomain) fun _ _ => mem_univ _
  have hφ₂ : IsScSmooth (E := ScBanach.paramProd (PV X) E') (F := KSrc X 𝒜 h) (withPar i 0 ⁻¹' domE M Φ χ x₀ W ∩ O) fun u => srcE M χ x₀ Φ (withPar i 0 u) - kcen X 𝒜 h :=
    (IsScSmooth.comp hU₁.isScDomain (isScDomain_univ _) (isScSmooth_srcE M Φ hx₀ hχ) ((withPar i).isScSmooth hU₁.isScDomain) fun _ _ => mem_univ _).sub hU₁.isScDomain (isScSmooth_const_of_mem_smooth (G := ScBanach.paramProd (PV X) E') hU₁.isScDomain hc)
  have hl₁ : IsScSmooth (E := KSrc X 𝒜 h) (F := ScBanach.const (Pr X.B → ℝ)) U fun v => -(lo 0 (ψ₀ (kcen X 𝒜 h + v))) :=
    IsScSmooth.comp hU.isScDomain (isScDomain_univ _) ((cOp (-(ContinuousLinearMap.id ℝ (Pr X.B → ℝ)))).isScSmooth (isScDomain_univ _)) (IsScSmooth.comp hU.isScDomain (isScDomain_univ _) (lo.isScSmooth (isScDomain_univ _)) hφ₁ fun _ _ => mem_univ _) fun _ _ => mem_univ _
  have B1 := isStrongBundleMap_of_action hS hU hφ₁ m1 hl₁ I.symm.toScOperator (ScOperator.id _)
  have B2 := isStrongBundleMap_of_action hS hU₁ hφ₂ m2 (lo.isScSmooth hU₁.isScDomain) (ScOperator.id _) I.toScOperator
  refine IsConjugateToBasicGerm.of_strongBundleIso hU hU₁ ⟨by change kcen X 𝒜 h + 0 ∈ W₀; rw [add_zero]; exact ⟨hcW, by rw [mem_preimage, e5]; exact h0O⟩, fun _ => le_rfl⟩ ⟨B1, B2, fun p hp => ?_, fun p hp => ?_⟩ ?_ (Eventually.of_forall fun v hv => ?_) H
  · refine Prod.ext ?_ ?_
    · change srcE M χ x₀ Φ (withPar i 0 (ψ₀ (kcen X 𝒜 h + p.1))) - kcen X 𝒜 h = p.1
      rw [e4, add_sub_cancel_left]
    · exact (congrArg (I 0) (hS.apply_neg (lo 0 (ψ₀ (kcen X 𝒜 h + p.1))) 0 ((I 0).symm p.2))).trans ((I 0).apply_symm_apply p.2)
  · have h1 : ψ₀ (kcen X 𝒜 h + (srcE M χ x₀ Φ (withPar i 0 p.1) - kcen X 𝒜 h)) = p.1 := by rw [add_sub_cancel, e2]
    refine Prod.ext h1 ?_
    change S (-(lo 0 (ψ₀ (kcen X 𝒜 h + (srcE M χ x₀ Φ (withPar i 0 p.1) - kcen X 𝒜 h))))) 0 ((I 0).symm (I 0 (S (lo 0 p.1) 0 p.2))) = p.2
    rw [h1, (I 0).symm_apply_apply, hS.neg_apply]
  · change ψ₀ (kcen X 𝒜 h + 0) = 0
    rw [add_zero, e5]
  · change S (-(lo 0 (ψ₀ (kcen X 𝒜 h + v)))) 0 ((I 0).symm (f (kcen X 𝒜 h + v) - f (kcen X 𝒜 h))) = (filE M Φ χ x₀ f (withPar i 0 (ψ₀ (kcen X 𝒜 h + v))) - filE M Φ χ x₀ (fun _ => f (kcen X 𝒜 h)) (withPar i 0 (ψ₀ (kcen X 𝒜 h + v)))) - (filE M Φ χ x₀ f 0 - filE M Φ χ x₀ (fun _ => f (kcen X 𝒜 h)) 0)
    have h1 : filE M Φ χ x₀ f 0 - filE M Φ χ x₀ (fun _ => f (kcen X 𝒜 h)) 0 = 0 := by rw [sub_eq_zero, filE, filE, hz]
    have h2 : filE M Φ χ x₀ f (withPar i 0 (ψ₀ (kcen X 𝒜 h + v))) = S (-(lo 0 (ψ₀ (kcen X 𝒜 h + v)))) 0 ((I 0).symm (f (kcen X 𝒜 h + v))) := by rw [filE, e4]; rfl
    rw [h1, sub_zero, h2, map_sub, map_sub]; rfl

end SFT.Filler
