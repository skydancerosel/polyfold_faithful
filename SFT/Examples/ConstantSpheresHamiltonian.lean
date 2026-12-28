import SFT.MarkedInvariance.ConstantSpheres
import SFT.Marked.EndTheorem
import SFT.Perturbation.ZeroOnClasses
import SFT.Lift.AdmissibleExample
import SFT.Invariance.ZeroBranch
import SFT.Invariance.ConstSphereGeneral
import SFT.Invariance.PerturbationInvariance
import SFT.Invariance.CompactnessTheoremCorollaries

/-!
# The constant spheres in the Hamiltonian with closed forms

The differential forms at the marked points enter the Hamiltonian of Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2, as variables `t_i`. For the Hamiltonian `H(t)` of `ConsistentPerturbation.markedHamiltonian`, the function `Θ₀ = 1` and a top form `Θ₁` the constant spheres with three marked points contribute to the coefficient of `ħ⁻¹ t₀² t₁`. This file shows that the coefficient is not `0`.

* `Weyl.MarkedPieces.H_withT_ne_zero`: from the integral of one class without ends to the coefficient of `H(t)`.
* **`ConsistentPerturbation.markedHamiltonian_sphereMon_ne_zero`**: the coefficient is not `0` for every consistent perturbation which is `0` on the class of the constant spheres, for a form `Θ₁` with support near a given point.
* `exists_perturbationData_zeroOnSpheres`, **`exists_markedHamiltonian_sphereMon_ne_zero`**: such perturbation data exist for each closed `Q` with `2 ≤ n` and non-degenerate periodic orbits.

The value of the coefficient is not computed, and nothing is stated for perturbations which are not `0` on the class of the constant spheres.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open NodedSurface Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q]

/-! ## 1. The coefficient of a word `t^w` without ends in `H(t)` -/

namespace Weyl.MarkedPieces

variable {O τ : Type*} {V : Vars O} {odd : τ → Prop} {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {X : Type*} (S : MarkedPieces V odd 𝕜 X)

/-- Whether the integral for a word is `0` does not depend on the order of the letters. -/
theorem c_ne_zero_of_perm {w w' : List τ} (hw : w.Perm w') (x : X) (l : List τ) (h : S.c x (l ++ w) ≠ 0) : S.c x (l ++ w') ≠ 0 := by
  induction hw generalizing l with
  | nil => exact h
  | cons i _ ih => simpa using ih (l ++ [i]) (by simpa using h)
  | swap i j w => rw [S.swap] at h; exact right_ne_zero_of_mul h
  | trans _ _ h1 h2 => exact h2 l (h1 l h)

variable [Finite τ]

/-- **The coefficient of `t^w ħ^{g-1} T^A` is not `0`** if exactly one class `x₀` without ends, of genus `g` and area `A`, contributes to it. -/
theorem H_withT_ne_zero {x₀ : X} {w : List τ} (hN : S.N x₀ = []) (hP : S.P x₀ = []) (hw : IsFree odd w) (hc : S.c x₀ w ≠ 0)
    (huniq : ∀ x w', S.N x = [] → S.P x = [] → S.g x = S.g x₀ → S.A x = S.A x₀ → S.c x w' ≠ 0 → x = x₀) : S.H.1 (withT ⟨0, 0, S.g x₀ - 1, S.A x₀⟩ (cnt w)) ≠ 0 := by
  classical
  set n : Mon (O ⊕ τ) := withT ⟨0, 0, S.g x₀ - 1, S.A x₀⟩ (cnt w)
  have hperm : w.Perm (wd (cnt w)) := perm_of_cnt (cnt_wd _).symm
  have hc' : S.c x₀ (wd (cnt w)) ≠ 0 := S.c_ne_zero_of_perm hperm x₀ [] hc
  have hnil : ∀ l : List O, cnt l = 0 → l = [] := fun l hl => List.perm_nil.1 (perm_of_cnt hl)
  have h1 : S.H.1 n = S.coef (x₀, cnt w) * ((S.term (x₀, cnt w)).1 n : 𝕜) := by
    rw [H_apply]
    refine finsum_eq_single _ _ fun i hi => ?_
    by_contra h
    obtain ⟨h0, h2, -⟩ := S.term_ne (Rat.cast_ne_zero.1 (right_ne_zero_of_mul h))
    rw [withT_cnt] at h2
    have h3 := congrArg (fun n : Mon (O ⊕ τ) => n.p.comapDomain Sum.inr Sum.inr_injective.injOn) h2
    have h4 := congrArg (fun n : Mon (O ⊕ τ) => n.p.comapDomain Sum.inl Sum.inl_injective.injOn) h2
    have h5 := congrArg (fun n : Mon (O ⊕ τ) => n.q.comapDomain Sum.inl Sum.inl_injective.injOn) h2
    have hl : ∀ (m : Mon O) (a : τ →₀ ℕ), (withT m a).p.comapDomain Sum.inl Sum.inl_injective.injOn = m.p := fun m a => by
      ext o
      rw [Finsupp.comapDomain_apply, withT, Finsupp.add_apply, Finsupp.mapDomain_apply Sum.inl_injective, Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
    have hl' : ∀ (m : Mon O) (a : τ →₀ ℕ), (withT m a).q.comapDomain Sum.inl Sum.inl_injective.injOn = m.q := fun m a => by
      ext o
      rw [Finsupp.comapDomain_apply, withT, Finsupp.mapDomain_apply Sum.inl_injective]
    simp only [n, withT_inr, cnt_wd, hl, hl'] at h3 h4 h5
    have h6 := congrArg Mon.h h2
    have h7 := congrArg Mon.A h2
    change S.g x₀ - 1 = S.g i.1 - 1 at h6
    change S.A x₀ = S.A i.1 at h7
    exact hi (Prod.ext (huniq i.1 _ (hnil _ h5.symm) (hnil _ h4.symm) (by omega) h7.symm h0) h3.symm)
  have hred : n.IsReduced (V.withForms τ odd) := isReduced_withT.2 ⟨fun o _ => ⟨Nat.zero_le _, Nat.zero_le _⟩, hw⟩
  have h4 : n = ⟨cnt ((S.N x₀).map Sum.inl), cnt ((S.P x₀).map Sum.inl ++ (wd (cnt w)).map Sum.inr), S.g x₀ - 1, S.A x₀⟩ := by
    rw [withT_cnt, cnt_wd, hN, hP]; rfl
  have h3 : (S.mword x₀ (wd (cnt w))).1 n ≠ 0 := by
    change (wordT _ _ _ _ _).1 n ≠ 0
    rw [wordT_apply, if_pos ⟨h4, h4 ▸ hred⟩]
    exact χ_ne_zero _
  rw [h1, term, if_neg hc']
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (Rat.cast_ne_zero.2 (χ_ne_zero _)) hc') (fac_ne_zero 𝕜 _)) (Rat.cast_ne_zero.2 h3)

end Weyl.MarkedPieces

/-! ## 2. The coefficient of `ħ⁻¹ t₀² t₁` in `H(t)` -/

section Main

variable [HasProperEmbedding E Q] {δ : WeightSequence J} {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0}

/-- The monomial `ħ⁻¹ t₀² t₁`, where the letter `true` is `t₁` and `false` is `t₀`. -/
def sphereMon (H : StableHamiltonian E Q n) : Weyl.Mon (Good H ⊕ Bool) := Weyl.MarkedPieces.withT ⟨0, 0, -1, 0⟩ (Weyl.cnt [true, false, false])

/-- **The constant spheres contribute to `H(t)`.** Let `Q` be closed, `2 ≤ n`, the periodic orbits non-degenerate, and `(𝒰, Λ)` a consistent perturbation of `∂̄_J̃` which is `0` on the class of the constant spheres with three marked points (`ZeroOnSpheres`). For each point `q₀` and each neighbourhood `O` of `q₀` there is a form `Θ₁ = ψ Φ^*c` of top degree `m = dim Q` with a function `ψ ≥ 0` with support in `O`, such that for `Θ₀ = 1` the coefficient of `ħ⁻¹ t₀² t₁` in `H(t)` is not `0`.

The frames `𝔉` and the order `L` of the ends are arbitrary. `Q` need not be connected, and no orientation of `Q` is chosen. The exact value is not computed here. For perturbations which are not `0` on this class nothing is stated. -/
theorem ConsistentPerturbation.markedHamiltonian_sphereMon_ne_zero (h : ConsistentPerturbation R 𝒰 Λ) (hz : ZeroOnSpheres (H := H) 𝒰 Λ) (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
    (L : Multiset (OrbitsStar H) → List (Good H)) (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (hN : H.IsNondegenerate) {m : ℕ} (hmE : m = finrank ℝ E) {q₀ : Q} {O : Set Q} (hO : O ∈ 𝓝 q₀) :
    ∃ (ψ : Q → ℝ) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ) (Φ : Q → E) (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) (c : E [⋀^Fin m]→L[ℝ] ℝ), (∀ q, 0 ≤ ψ q) ∧ tsupport ψ ⊆ O ∧ (∀ b, ManifoldForm.extDeriv (twoLetters (cutForm ψ Φ c) b) = 0) ∧
      (h.markedHamiltonian hn hR 𝔉 L hL hN (twoLetters (cutForm ψ Φ c)) (contMDiffForm_twoLetters (contMDiffForm_cutForm hψ hΦ c))).1 (sphereMon H) ≠ 0 := by
  classical
  have hd := H.dim
  have hm : 0 < m := by omega
  have hmi : (m : ℤ) + 1 = 2 * n := by omega
  obtain ⟨P, hP⟩ := exists_ncard_eq_three
  have g0 : GoodEnds 𝔉.orbPar (0 : Multiset (OrbitsStar H)) := goodEnds_zero _
  obtain ⟨o, ho, ho'⟩ := h.over.exists_orientation_lists hn hR 𝔉 (sphereCls H) (m : ℤ) g0 g0 ((L 0).map fun g => some g.1) ((L 0).map fun g => some g.1)
  obtain ⟨ψ, hψ, Φ, hΦ, c, h1, h2, -, h3'⟩ := exists_partValue_ne_zero hP hz h.over (hn := hn) (hR := hR) hm hmE hmi ho hO
  have h3 := h3' (spForm R hψ hΦ c) 6 (by norm_num) (hasSphereValues_spForm hP hz h.over hm hψ hΦ c)
  refine ⟨ψ, hψ, Φ, hΦ, c, h1, h2, extDeriv_twoLetters (extDeriv_top hmE _), ?_⟩
  have hL0 : L 0 = [] := by
    have := hL 0 fun _ h => by simp at h
    exact List.map_eq_nil_iff.1 (Multiset.coe_eq_zero _ |>.1 this)
  set S := h.markedPieces hn hR 𝔉 L hL hN (twoLetters (cutForm ψ Φ c)) (contMDiffForm_twoLetters (contMDiffForm_cutForm hψ hΦ c)) with hS
  have hc : S.c ((sphereCls H).withMarks 0) [true, false, false] ≠ 0 := by
    change (h.classIntegrals hn hR 𝔉 L hL hN (twoLetters (cutForm ψ Φ c)) (contMDiffForm_twoLetters (contMDiffForm_cutForm hψ hΦ c))).c (sphereCls H) [true, false, false] ≠ 0
    rw [h.classIntegrals_c hn hR 𝔉 L hL hN (d := oneDeg m) _ _ (sphereCls H) [true, false, false] (o := o) (fun _ _ => ho) (fun _ _ => ho'), dif_pos ⟨isConn_sphereCls, rfl, g0, g0⟩]
    exact h3
  have hw : Weyl.MarkedPieces.IsFree (fun b => Odd (oneDeg m b)) [true, false, false] := fun i hi => by
    cases i
    · exact absurd hi (by simp [oneDeg])
    · simp
  refine S.H_withT_ne_zero (x₀ := (sphereCls H).withMarks 0) (w := [true, false, false]) hL0 hL0 hw hc fun x w' e1 e2 e3 e4 h4 => ?_
  have h5 : x.1.2.1 = 0 ∧ (h.classIntegrals hn hR 𝔉 L hL hN (twoLetters (cutForm ψ Φ c)) (contMDiffForm_twoLetters (contMDiffForm_cutForm hψ hΦ c))).c (x.withMarks w'.length) w' ≠ 0 := ite_ne_right_iff.1 h4
  have h6 := (h.classIntegrals hn hR 𝔉 L hL hN (twoLetters (cutForm ψ Φ c)) (contMDiffForm_twoLetters (contMDiffForm_cutForm hψ hΦ c))).supp _ _ h5.2
  have e : ∀ s : Multiset (OrbitsStar H), AllGood s → L s = [] → s = 0 := fun s hs h0 => by rw [← hL s hs, h0]; rfl
  have e1' : x.1.2.2.1 = 0 := e _ h6.2.2.1 e1
  have e2' : x.1.2.2.2 = 0 := e _ h6.2.2.2 e2
  have e4' : x.2 = 0 := e4
  obtain ⟨t, ht⟩ := Multiset.card_eq_one.1 (show Multiset.card x.1.1 = 1 from h6.1)
  have e3' : t = 0 := by
    have e3 : x.1.1.sum = ({0} : Multiset ℕ).sum := by exact_mod_cast e3
    rw [ht] at e3; simpa using e3
  obtain ⟨⟨g, r, s, s'⟩, A⟩ := x
  simp only at ht e1' e2' e4' h5
  rw [ht, e3', e1', e2', e4', h5.1]; rfl

/-- **Perturbation data which are `0` on the class of the constant spheres exist**, for each weight sequence `δ` and each representative `R` of `∂̄_J̃`. -/
theorem exists_perturbationData_zeroOnSpheres (hn : 2 ≤ n) (δ : WeightSequence J) (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) :
    ∃ 𝒟 : BClass H → ClassData δ, PerturbationData R 𝒟 ∧ ZeroOnSpheres (H := H) (unionU 𝒟) (unionΛ 𝒟) := by
  obtain ⟨P, hP⟩ := exists_ncard_eq_three
  have hF := (isTameFredholm_rep hn hR).1
  have key : ∀ α : Building H 3 (δ.δ 0).δ, α.IsHolomorphic → α.cls = sphereCls H → ∃ q, buildingClass δ α = Building.constClass δ hP q := fun α hα hcls => by
    obtain ⟨x, -⟩ := exists_sphere_of_inv (inv_of_cls hcls) le_rfl (δ.δ 0).pos
    obtain ⟨f⟩ := hα.exists_iso_constSphere (inv_of_cls hcls) hP x
    exact ⟨_, buildingClass_eq.2 ⟨f⟩⟩
  obtain ⟨𝒟, h𝒟, h1⟩ := exists_perturbationData_zero hn (moduliCompact hn δ) R hR {sphereCls H} (fun a ha => by rw [mem_singleton_iff.1 ha]; exact isConn_sphereCls)
    (fun a ha => by
      rw [mem_singleton_iff.1 ha]
      refine iSup_le fun γ => ?_
      have h2 : γ.1.inv = sphereInv := by rw [γ.2.2]; simp [sphereCls, BClass.inv, sphereInv]
      obtain ⟨-, -, -, -, -, -, h3⟩ := exists_sphere_of_inv h2 le_rfl (δ.δ 0).pos
      rw [h3]; simp)
    fun x hx a ha hxa => isInGeneralPositionAt_of_level hR hF (fun α hα hcls y hy => by
      obtain ⟨q, hq⟩ := key α hα (hcls.trans (mem_singleton_iff.1 ha))
      exact isInGeneralPositionAt_constSphere hR q hP hn (hy.trans hq)) hx hxa
  refine ⟨𝒟, h𝒟, fun α hα _ => (h𝒟.consistent hn hR).hol α hα, fun α e hα _ => ?_⟩
  have hne : sphereCls H ∉ emptyClasses δ := fun hne => by
    obtain ⟨x, -⟩ := exists_sphere_of_inv (inv_of_cls hα) le_rfl (δ.δ 0).pos
    have h2 := (isHolomorphic_constSphere (H := H) (α.data.u x) hP δ).cls_notMem
    rw [cls_constSphere hP] at h2
    exact h2 hne
  rw [unionΛ_formClass, hα, (h1 _ rfl hne).2]

/-- **There are choices for which the constant spheres contribute to `H(t)`.** `Q` is closed, `2 ≤ n`, and the periodic orbits are non-degenerate. For each weight sequence `δ` there are a representative `R` of `∂̄_J̃` and perturbation data `𝒟`, such that for all frames `𝔉`, all orders `L` of the ends, each point `q₀` and each neighbourhood `O` of `q₀` there is a form `Θ₁ = ψ Φ^*c` of top degree, `ψ ≥ 0`, with support in `O`, for which the coefficient of `ħ⁻¹ t₀² t₁` in `H(t)` with `Θ₀ = 1` is not `0`. In particular `H(t) ≠ 0`. -/
theorem exists_markedHamiltonian_sphereMon_ne_zero (hn : 2 ≤ n) (hN : H.IsNondegenerate) (δ : WeightSequence J) :
    ∃ (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝒟 : BClass H → ClassData δ) (h𝒟 : PerturbationData R 𝒟), ∀ (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
      (L : Multiset (OrbitsStar H) → List (Good H)) (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (q₀ : Q), ∀ O ∈ 𝓝 q₀,
      ∃ (ψ : Q → ℝ) (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ ψ) (Φ : Q → E) (hΦ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ) (c : E [⋀^Fin (finrank ℝ E)]→L[ℝ] ℝ), (∀ q, 0 ≤ ψ q) ∧ tsupport ψ ⊆ O ∧ (∀ b, ManifoldForm.extDeriv (twoLetters (cutForm ψ Φ c) b) = 0) ∧
        ((h𝒟.consistent hn hR).markedHamiltonian hn hR 𝔉 L hL hN (twoLetters (cutForm ψ Φ c)) (contMDiffForm_twoLetters (contMDiffForm_cutForm hψ hΦ c))).1 (sphereMon H) ≠ 0 := by
  obtain ⟨R, hR⟩ := Quotient.exists_rep (dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions)
  obtain ⟨𝒟, h𝒟, hz⟩ := exists_perturbationData_zeroOnSpheres hn δ R hR
  exact ⟨R, hR, 𝒟, h𝒟, fun 𝔉 L hL q₀ O hO => (h𝒟.consistent hn hR).markedHamiltonian_sphereMon_ne_zero hz hn hR 𝔉 L hL hN rfl hO⟩

end Main

end SFT
