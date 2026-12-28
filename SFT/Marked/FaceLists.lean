import SFT.Marked.FaceValue
import SFT.Marked.BranchNearby

/-!
# The boundary measure near one solution with two floors, for the orientations of lists of ends

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4.

* **`ConsistentPerturbation.exists_boundaryMeasure_lists`**: at each solution `join v u M` without trivial cylinders on its floors, for orientations which belong to the lists of the ends of `join v u M`, `u` and `v`, the formula of `boundaryMeasure_bdPart_eq` holds with the sign `(-1)^{ind u} · faceSign`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.Linearization15 Polyfold.MPolyfold
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building
open SFT.Fredholm (Ambient)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}
  {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} (h : ConsistentPerturbation R 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
  {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i))

namespace ConsistentPerturbation

open Classical in
set_option maxHeartbeats 12800000 in
-- the statement has three families of sheets
include h in
/-- **The boundary measure of `Ω_w` near a solution with two floors, for orientations which belong to lists of ends.** The solutions near `u` have the dimension `p`, those near `v` the dimension `q`, and one of them may be `0`. The objects `xu`, `xv` over `u`, `v` do not depend on the orientations, on the forms and on the degrees. -/
theorem exists_boundaryMeasure_lists (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) {v u : Building H 3 (δ.δ 0).δ} (hv : v.data.top = 0) (hu : u.data.top = 0) (M : PMatching v u)
    (nv : ∀ z, ¬ v.data.IsTrivialCyl z) (nu : ∀ z, ¬ u.data.IsTrivialCyl z) (cv : v.cls.IsConn) (cu : u.cls.IsConn) (hb : (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls.IsConn) (hα : IsSolutionFor 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M)) :
    ∃ xu xv : R.S.A.X.PObj.Level 1, R.g (R.S.A.X.PObj.levelVal 1 xu) = buildingClass δ u ∧ R.g (R.S.A.X.PObj.levelVal 1 xv) = buildingClass δ v ∧ ∀ (dv : Deco 𝔉.basePoint v) (du : Deco 𝔉.basePoint u), Fits M dv du →
    ∀ (w : List τ) {p q : ℕ} (_ : p + q = wordDeg d w) (hm : 0 < wordDeg d w) (_ : HasInd R u ((p : ℤ) + 1)) (_ : HasInd R v ((q : ℤ) + 1)) (_ : HasInd R (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (((wordDeg d w + 1 : ℕ) : ℤ) + 1))
    {o ou ov : PtOrientation R hn hR} (ho : IsOrOver (indexClassPart R 𝒰 (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls (wordDeg d w + 1 : ℕ)) o) (_ : IsOrOver (indexClassPart R 𝒰 u.cls p) ou) (_ : IsOrOver (indexClassPart R 𝒰 v.cls q) ov)
    (_ : IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls (wordDeg d w + 1 : ℕ)) ((freeNeg M du).map u.data.orbit ++ dv.N.map v.data.orbit) (du.P.map u.data.orbit ++ (freePos M dv).map v.data.orbit) o)
    (_ : IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 u.cls p) (du.N.map u.data.orbit) (du.P.map u.data.orbit) ou) (_ : IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 v.cls q) (dv.N.map v.data.orbit) (dv.P.map v.data.orbit) ov)
    (Cu : R.S.A.X.OrientedTameStructure p ((indexClassPart R 𝒰 u.cls p).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 xu)) (hCus : 0 < p → ∀ i, Cu.M i ∈ (R.S.A.baseEP.epFormsInftyEval p).msheets)
    (hCu : Cu.Represents (extT (indexClassPart R 𝒰 u.cls p) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) ou)))
    (Cv : R.S.A.X.OrientedTameStructure q ((indexClassPart R 𝒰 v.cls q).indicator (modelTheta R Λ)) (R.S.A.X.PObj.levelVal 1 xv)) (hCvs : 0 < q → ∀ i, Cv.M i ∈ (R.S.A.baseEP.epFormsInftyEval q).msheets)
    (hCv : Cv.Represents (extT (indexClassPart R 𝒰 v.cls q) (modelTheta R Λ) (canonicalOrientation (pullΛ R Λ) (isTameFredholm_rep hn hR).1.2 (hasScPlusSectionsThrough_rep R) ov))),
    ∃ W₁ : Set (BldSpace δ), IsOpen W₁ ∧ buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∈ W₁ ∧ ∀ W ⊆ W₁, IsOpen W → buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) ∈ W →
      ∃ D ∈ @nhds (BldSpace δ) _ (buildingClass δ v), ∃ D' ∈ @nhds (BldSpace δ) _ (buildingClass δ u), ∀ K ⊆ D, ∀ K' ⊆ D', MeasurableSet[borel (BldSpace δ)] K → MeasurableSet[borel (BldSpace δ)] K' →
        MeasurableSet[R.S.A.baseEP.bdSigma (wordDeg d w) (indexClassPart R 𝒰 (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls (wordDeg d w + 1 : ℕ)) (modelTheta R Λ)] (bdPart R 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls (wordDeg d w) (W ∩ joinSet v.cls u.cls K K')) ∧
        h.boundaryMeasure hm subset_rfl ho (h.isCompact_support_index hR (isTameFredholm_rep hn hR).1 (isTameFredholm_rep hn hR).2 _) (evalClass R Θ hΘ w) (bdPart R 𝒰 Λ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M).cls (wordDeg d w) (W ∩ joinSet v.cls u.cls K K')) =
          (wt (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) : ℝ) * ((((-1) ^ (p + 1) * faceSign M dv du 𝔉.orbPar : ℚ) : ℝ) * ∑ I : Finset (Fin w.length), if hI : wordDeg d (Weyl.restrictWord w Iᶜ) = p ∧ wordDeg d (Weyl.restrictWord w I) = q then
            (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour I) * (floorValue Λ ou Cu (castForm hI.1 (evalEp Θ hΘ (Weyl.restrictWord w Iᶜ))) K' * floorValue Λ ov Cv (castForm hI.2 (evalEp Θ hΘ (Weyl.restrictWord w I))) K) else 0) := by
  obtain ⟨hF, hft⟩ := isTameFredholm_rep hn hR
  obtain ⟨x₀, hx₀⟩ := surjective_g R (buildingClass δ (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M))
  obtain ⟨x, rfl, -⟩ := h.exists_level hR hF hα hx₀
  obtain ⟨𝒥, _, T, xb, Tb, 𝔤, e, S, hS, O, N, bv, bu, -, -, hO, hsep, hT, -, hbv, hbu, hg, -⟩ := h.exists_orientedProduct_lists hn hR 𝔉 𝒜 hv hu M nv nu hα hx₀
  have hgu : R.g (R.S.A.X.PObj.levelVal 1 (xb bu)) = buildingClass δ u := (buildingClass_bld (Tb bu) (Tb bu).mem).symm.trans (buildingClass_eq.2 ⟨hg.isou.some.symm⟩)
  have hgv : R.g (R.S.A.X.PObj.levelVal 1 (xb bv)) = buildingClass δ v := (buildingClass_bld (Tb bv) (Tb bv).mem).symm.trans (buildingClass_eq.2 ⟨hg.isov.some.symm⟩)
  have hfl := h.isSolutionFor_iff_floors.1 hα
  have su : IsSolutionFor 𝒰 Λ u := (hfl.2 1 le_rfl).iso (floorBlock_join_upp hv hu M nu)
  have sv : IsSolutionFor 𝒰 Λ v := (hfl.2 0 (Nat.zero_le _)).iso (floorBlock_join_low hv hu M nv)
  refine ⟨xb bu, xb bv, hgu, hgv, fun dv du hd w p q hpq hm hiu hiv hij o ou ov ho hou hov lo lou lov Cu hCus hCu Cv hCvs hCv => ?_⟩
  have hxb := h.mem_indexClassPart_of_solution hn hR hα hij hx₀
  have hxu := h.mem_indexClassPart_of_solution hn hR su hiu hgu
  have hxv := h.mem_indexClassPart_of_solution hn hR sv hiv hgv
  have hprod := h.eventually_isBranchProduct hn hR 𝔉 𝒜 nv nu hα hx₀ hS hO hbv hbu hd (h.isOpen_indexClassPart _) hxb hxu hxv lo lou lov hou hov (k := p + 1) (by exact_mod_cast hiu)
  obtain ⟨C, hC⟩ := (h.tameOrientedOver_of_orientation (hF := hF) (hft := hft) (hsec := hasScPlusSectionsThrough_rep R) subset_rfl ho).exists_represents (R.S.A.X.PObj.levelVal 1 x) (by
    have h3 := (h.exists_level hR hF hα hx₀).choose_spec.2.2.1
    change (0 : ℚ) < (indexClassPart R 𝒰 _ (wordDeg d w + 1 : ℕ)).indicator (modelTheta R Λ) _
    rw [indicator_of_mem hxb]
    change (0 : ℚ) < ((pullΛ R Λ (R.F _) : ℚ≥0) : ℚ)
    exact_mod_cast h3)
  exact h.boundaryMeasure_bdPart_eq hn hR Θ hΘ cv cu hα hx₀ hb hS hO hsep hg hbv hbu ⟨N, hT⟩ (neg_one_pow_mul_faceSign_eq_one_or M dv du 𝔉.orbPar (p + 1)) (Z₀ := ∅)
    (hprod.mono fun a h1 hd hp y yu yv hy hyS hyu hyv k1 k2 k3 => ⟨_, Or.inl rfl, fun _ => rfl, h1 hd hp y yu yv hy hyS hyu hyv k1 k2 k3⟩)
    w hpq hm ho hxb hxu hxv C ⟨univ, Filter.univ_mem, fun i V _ _ c => by simp⟩ hC Cu hCus hCu Cv hCvs hCv

end ConsistentPerturbation

end SFT
