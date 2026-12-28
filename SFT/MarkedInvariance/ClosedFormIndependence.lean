import SFT.MarkedInvariance.ClosedFormInvariance
import SFT.MarkedInvariance.SelectPaper
import SFT.MarkedInvariance.BlockLocalFormula
import SFT.MarkedInvariance.SphereSplit
import SFT.MarkedInvariance.KappaNonzero
import SFT.Invariance.HbarInvarianceFromParts
import SFT.Invariance.PaperPeriods
import SFT.Marked.EndTheorem

/-!
# The homology with closed forms does not depend on the perturbation

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 2.2 to 2.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 16 and 18.

Let `𝒟₀`, `𝒟₁` be the data of two perturbations for the same `J`, weight sequence `δ` and representative `R` of `∂̄_J̃`, and let `Θ_i` be finitely many closed forms and `β_i` smooth forms of the degrees `deg Θ_i - 1`.

* `ConsistentPerturbation.markedHbarHam`: the full Hamiltonian `H(t)` over `ħ`; its series is `markedHamiltonian` (`markedHbarHam_H`).
* **`exists_hbarHomologyEquiv_closedForms`**: the homologies for `(𝒟₀, Θ)` and `(𝒟₁, Θ + dβ)` over the powers `ħ^g`, `g ≥ 0`, are isomorphic as algebras over the series in `t_i`, `ħ` and `T`.
* **`exists_paperHomologyEquiv_closedForms`**: the same on the algebra of the source, if `dλ(v, Jv) ≥ 0`; **`exists_paperHomologyEquiv_closedForms_contact`**: for contact forms, with Laurent polynomials in `T`.

One statement is a hypothesis here, for all perturbations of the blocks between `𝒟₀` and `𝒟₁`: `UnionsBetween`, the product formula for unions of blocks. It is proved in `ClosedFormTheorem`, where the theorems are stated without it.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory Module
open scoped Manifold ContDiff NNRat NNReal
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} [T2Space Q] [CompactSpace Q]

theorem extDeriv_add_extDeriv {m : ℕ} {Θ : ManifoldForm 𝓘(ℝ, E) Q (m + 1)} {β : ManifoldForm 𝓘(ℝ, E) Q m} (hΘ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ Θ) (hβ : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ β) (h : ManifoldForm.extDeriv Θ = 0) :
    ManifoldForm.extDeriv (Θ + ManifoldForm.extDeriv β) = 0 := by
  have h1 : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (ManifoldForm.extDeriv β) := ManifoldForm.ContMDiffForm.extDeriv (r := ∞) hβ
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  rw [ManifoldForm.extDeriv_add (hΘ.of_le (one_le_two.trans h2)) (h1.of_le (one_le_two.trans h2)), h, ManifoldForm.extDeriv_extDeriv (hβ.of_le h2), add_zero]

/-- `Θ + dβ` is closed. -/
theorem extDeriv_add_primD : ∀ {k : ℕ} {Θ : ManifoldForm 𝓘(ℝ, E) Q k} {β : ManifoldForm 𝓘(ℝ, E) Q (k - 1)}, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ Θ → ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ β → ManifoldForm.extDeriv Θ = 0 → ManifoldForm.extDeriv (Θ + primD β) = 0
  | 0, Θ, _, _, _, h => by rw [show primD _ = (0 : ManifoldForm 𝓘(ℝ, E) Q 0) from rfl, add_zero]; exact h
  | _ + 1, _, _, hΘ, hβ, h => extDeriv_add_extDeriv hΘ hβ h

/-! ## 1. The change of the name of the parity -/

section Par

variable {hN : H.IsNondegenerate} {par par' : orbits H → ZMod 2} {τ : Type*} [Finite τ] {odd : τ → Prop} {K : ℝ≥0}

theorem ClassIntegrals.withPar_periodBound (I : ClassIntegrals hN par odd ℝ) (hp : par = par') (h : I.toPieces.PeriodBound K) : (I.withPar hp).toPieces.PeriodBound K := by
  subst hp; exact h

/-- An isomorphism of the homologies for one name of the parity gives one for the other name. -/
theorem ClassIntegrals.withPar_iso (I₀ I₁ : ClassIntegrals hN par odd ℝ) (hp : par = par') (r : ∀ s₀ g₀ b₀ s₁ g₁ b₁, (I₀.toPieces.hbarHam (K := K) s₀ g₀ b₀).IsoOverCoeff (I₁.toPieces.hbarHam s₁ g₁ b₁)) (s₀ g₀ b₀ s₁ g₁ b₁) :
    ((I₀.withPar hp).toPieces.hbarHam (K := K) s₀ g₀ b₀).IsoOverCoeff ((I₁.withPar hp).toPieces.hbarHam s₁ g₁ b₁) := by
  subst hp; exact r s₀ g₀ b₀ s₁ g₁ b₁

/-- `withPar_iso` on the algebra of the source. -/
theorem ClassIntegrals.withPar_iso_WP {pol : Prop} (I₀ I₁ : ClassIntegrals hN par odd ℝ) (hp : par = par')
    (r : ∀ s₀ g₀ b₀ s₁ g₁ b₁, ∃ (k₀ : ((vars hN par).withForms τ odd).AdmP pol (support (I₀.toPieces.hbarHam (K := K) s₀ g₀ b₀).H.1)) (k₁ : ((vars hN par).withForms τ odd).AdmP pol (support (I₁.toPieces.hbarHam (K := K) s₁ g₁ b₁).H.1)),
      ((I₀.toPieces.hbarHam s₀ g₀ b₀).toPOver k₀).IsoOverCoeff ((I₁.toPieces.hbarHam s₁ g₁ b₁).toPOver k₁)) (s₀ g₀ b₀ s₁ g₁ b₁) :
    ∃ (k₀ : ((vars hN par').withForms τ odd).AdmP pol (support ((I₀.withPar hp).toPieces.hbarHam (K := K) s₀ g₀ b₀).H.1)) (k₁ : ((vars hN par').withForms τ odd).AdmP pol (support ((I₁.withPar hp).toPieces.hbarHam (K := K) s₁ g₁ b₁).H.1)),
      (((I₀.withPar hp).toPieces.hbarHam s₀ g₀ b₀).toPOver k₀).IsoOverCoeff (((I₁.withPar hp).toPieces.hbarHam s₁ g₁ b₁).toPOver k₁) := by
  subst hp; exact r s₀ g₀ b₀ s₁ g₁ b₁

end Par

variable {J : H.CompatibleJ} [HasProperEmbedding E Q] {δ : WeightSequence J} {R : CRRep δ}

/-! ## 2. Periods, areas and Euler characteristics of the curves and the blocks -/

section Periods

variable {𝒰 𝒰₀ 𝒰₁ : Set (BldSpace δ)} {Λ Λ₀ Λ₁ : FormSpace δ → ℚ≥0} (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
  (L : Multiset (OrbitsStar H) → List (Good H)) (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (hN : H.IsNondegenerate)
  {K : ℝ≥0} (hK : ∀ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic → |totalPeriod γ.inv.2.2 - totalPeriod γ.inv.2.1| ≤ K * γ.inv.1.1)
  {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i))

/-- An integral which is not `0` gives a holomorphic building with the same invariants. -/
theorem ConsistentPerturbation.exists_hol_of_classIntegrals (h : ConsistentPerturbation R 𝒰 Λ) {x : BClass H} {w : List τ} (hx : (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).toPieces.c x w ≠ 0) :
    ∃ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic ∧ γ.inv = (x.withMarks w.length).inv := by
  have h1 : (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).c (x.withMarks w.length) w ≠ 0 := (ite_ne_right_iff.1 hx).2
  obtain ⟨-, α, h2, h3, -⟩ := h.exists_solution_of_coefficient hn hR 𝔉 Θ hΘ h1
  obtain ⟨γ, h4, h5⟩ := h.exists_isHolomorphic h3.1 h3.2
  exact ⟨γ, h4, h5.trans ((inv_cls α).symm.trans (congrArg BClass.inv h2))⟩

/-- The classes of the curves satisfy `IsElementary`. -/
theorem ConsistentPerturbation.isElementary_toPieces (h : ConsistentPerturbation R 𝒰 Λ) :
    ((h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).toPieces.toFam (h.periodBound_toPieces hn hR 𝔉 L hL hN hK Θ hΘ)).IsElementary := by
  set I := h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ with hI
  refine ⟨fun x w hx => (I.nonneg _ _ (ite_ne_right_iff.1 hx).2).2, fun x w hx => ?_, fun x w hx hA => ?_⟩
  · obtain ⟨-, -, g1, g2⟩ := I.supp _ _ (ite_ne_right_iff.1 hx).2
    obtain ⟨γ, h4, h7⟩ := h.exists_hol_of_classIntegrals hn hR 𝔉 L hL hN Θ hΘ hx
    have h6 := (abs_le.1 (hK γ h4)).1
    rw [h7] at h6
    have e1 : ((I.toPieces.N x).map (vars hN 𝔉.orbPar).T).sum = totalPeriod x.1.2.2.1 := I.sumT_L g1
    have e2 : ((I.toPieces.P x).map (vars hN 𝔉.orbPar).T).sum = totalPeriod x.1.2.2.2 := I.sumT_L g2
    change ((I.toPieces.N x).map (vars hN 𝔉.orbPar).T).sum ≤ ((I.toPieces.P x).map (vars hN 𝔉.orbPar).T).sum + K * x.2
    rw [e1, e2]
    change -(K * x.2) ≤ totalPeriod x.1.2.2.2 - totalPeriod x.1.2.2.1 at h6
    linarith
  · obtain ⟨hc, -, g1, g2⟩ := I.supp _ _ (ite_ne_right_iff.1 hx).2
    obtain ⟨γ, -, h7⟩ := h.exists_hol_of_classIntegrals hn hR 𝔉 L hL hN Θ hΘ hx
    have h8 := γ.one_le_of_area_eq_zero (by rw [h7]; exact hA)
    rw [h7] at h8
    change (1 : ℤ) ≤ -x.inv.1.2.1 + w.length at h8
    have h9 := curve_nu I (x := x) hc g1 g2
    change 1 ≤ 2 * (x.1.1.sum - 1) + ((I.LN x).length : ℤ) + (I.LP x).length + w.length
    linarith

variable (hJ : J.DlamNonneg) {pol : Prop} (hpol : pol → H.om = dForm H.lam)

include hJ hpol in
/-- The periods and the area of a holomorphic building. -/
theorem Building.periods_of_isHolomorphic {γ : Building H 3 (δ.δ 0).δ} (hγ : γ.IsHolomorphic) : totalPeriod γ.inv.2.1 ≤ totalPeriod γ.inv.2.2 ∧ (pol → γ.inv.1.1 + totalPeriod γ.inv.2.1 ≤ totalPeriod γ.inv.2.2) :=
  ⟨γ.totalPeriod_neg_le hJ hγ, fun hp => by have := Building.totalPeriod_sub_eq_area (hpol hp) le_rfl (δ.δ 0).pos γ; linarith⟩

include hJ hpol in
theorem ConsistentPerturbation.hasPeriods_toPieces (h : ConsistentPerturbation R 𝒰 Λ) :
    ((h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).toPieces.toFam (h.periodBound_toPieces hn hR 𝔉 L hL hN hK Θ hΘ)).HasPeriods pol := fun x w hx => by
  set I := h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ with hI
  obtain ⟨-, -, g1, g2⟩ := I.supp _ _ (ite_ne_right_iff.1 hx).2
  obtain ⟨γ, h4, h7⟩ := h.exists_hol_of_classIntegrals hn hR 𝔉 L hL hN Θ hΘ hx
  have h6 := Building.periods_of_isHolomorphic hJ hpol h4
  rw [h7] at h6
  have e1 : ((I.toPieces.N x).map (vars hN 𝔉.orbPar).T).sum = totalPeriod x.1.2.2.1 := I.sumT_L g1
  have e2 : ((I.toPieces.P x).map (vars hN 𝔉.orbPar).T).sum = totalPeriod x.1.2.2.2 := I.sumT_L g2
  change ((I.toPieces.N x).map (vars hN 𝔉.orbPar).T).sum ≤ ((I.toPieces.P x).map (vars hN 𝔉.orbPar).T).sum ∧ (pol → x.2 + ((I.toPieces.N x).map (vars hN 𝔉.orbPar).T).sum ≤ ((I.toPieces.P x).map (vars hN 𝔉.orbPar).T).sum)
  rw [e1, e2]
  exact h6

include hJ hpol in
theorem SpherePerturbation.hasPeriods_connFam (h : SpherePerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) {ρ : ℝ → ℝ} (hρ : IsRise ρ) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i))
    {k : ℕ} (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η) (hk : Odd k) (κ : ℝ) : (h.connFam hn hR 𝔉 hρ Θ β hΘ hβ η hη L hL κ hk hN hK).HasPeriods pol := fun y w hv => by
  obtain ⟨-, hv⟩ := (@ite_ne_right_iff _ _ (Classical.propDecidable _) _ _).1 hv
  obtain ⟨-, h1, α, h2, h3, -⟩ := h.exists_of_blockCoeff_ne hn hR 𝔉 hρ Θ β hΘ hβ η hη L κ hv
  obtain ⟨t, h4, -, h5, h6, -⟩ := h.exists_inv hn h3 h2
  change ((L y.1.2.2.1).map (vars hN 𝔉.orbPar).T).sum ≤ ((L y.1.2.2.2).map (vars hN 𝔉.orbPar).T).sum ∧ (pol → y.2 + ((L y.1.2.2.1).map (vars hN 𝔉.orbPar).T).sum ≤ ((L y.1.2.2.2).map (vars hN 𝔉.orbPar).T).sum)
  rw [SpherePerturbation.sumT_list hN _ h1.eqN, SpherePerturbation.sumT_list hN _ h1.eqP]
  change totalPeriod y.1.2.2.1 ≤ totalPeriod y.1.2.2.2 ∧ (pol → y.2 + totalPeriod y.1.2.2.1 ≤ totalPeriod y.1.2.2.2)
  rw [h5, h6]
  rcases h4 with rfl | h4
  · exact ⟨le_rfl, fun _ => (zero_add (totalPeriod (0 : Multiset (OrbitsStar H)))).le⟩
  · obtain ⟨γ, h7, rfl⟩ := maxHeight_ne_zero_iff.1 h4
    exact Building.periods_of_isHolomorphic hJ hpol h7

/-! ## 3. The full Hamiltonian over `ħ` -/

variable [Finite τ]

/-- **The full Hamiltonian `H(t)` over `ħ`**, in the algebra with the parity `czParity J`. -/
def ConsistentPerturbation.markedHbarHam (h : ConsistentPerturbation R 𝒰 Λ) (hcl : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) : Weyl.HbarHam (Weyl.hbarPartOver ℝ (Set.range Sum.inr) (Weyl.isWeylT (vars hN (czParity J)) K fun i => Odd (d i))) :=
  (h.markedPieces hn hR 𝔉 L hL hN Θ hΘ).hbarHam (ClassIntegrals.withPar_periodBound _ 𝔉.orbPar_eq (h.periodBound_toPieces hn hR 𝔉 L hL hN hK Θ hΘ)) (ClassIntegrals.genus_toPieces _) (h.boundary_markedPieces hn hR 𝔉 L hL hN Θ hΘ hcl)

/-- The series of `markedHbarHam` is `markedHamiltonian`. -/
theorem ConsistentPerturbation.markedHbarHam_H (h : ConsistentPerturbation R 𝒰 Λ) (hcl : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) : (h.markedHbarHam hn hR 𝔉 L hL hN hK Θ hΘ hcl).H.1 = (h.markedHamiltonian hn hR 𝔉 L hL hN Θ hΘ).1 :=
  Weyl.MarkedPieces.toFam_sum _ _

end Periods

/-! ## 4. The independence -/

section Independence

variable (hn : 2 ≤ n) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
  (L : Multiset (OrbitsStar H) → List (Good H)) (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (hN : H.IsNondegenerate)
  {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (β : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i - 1)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i)) (hβ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (β i))

/-- **The product formulas near the pairs of a curve and a block** hold for each perturbation of the blocks. -/
theorem SpherePerturbation.hasLocalBlockProducts {𝒰₀ 𝒰₁ 𝒰 : Set (BldSpace δ)} {Λ₀ Λ₁ Λ : FormSpace δ → ℚ≥0} (h : SpherePerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (h₀ : ConsistentPerturbation R 𝒰₀ Λ₀) (h₁ : ConsistentPerturbation R 𝒰₁ Λ₁) {ρ : ℝ → ℝ} (hρ : IsRise ρ)
    (hΘ₁ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i + primD (β i))) {k : ℕ} (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η) (hk : Odd k) :
    h.HasLocalBlockProducts h₀ h₁ hn hR 𝔉 hρ Θ β hΘ hβ hΘ₁ η hη hk hN := fun I 𝒪 𝒪₀ 𝒪₁ i w g1 g2 _ a a' =>
  ⟨h.upperLocalProduct h₀ h₁ I 𝒪 𝒪₀ hρ Θ β hΘ hβ η hη hk.pos w a a' g1 g2, h.lowerLocalProduct h₀ h₁ I 𝒪 𝒪₁ hρ Θ β hΘ hβ hΘ₁ η hη hk.pos w a a' g1 g2⟩

/-- **The product formula for unions of blocks**, `UnionIdentity`, for each perturbation of the blocks between two given perturbations which is a product over the parts and does not depend on the value of the sphere (`UnionPerturbation`), whose solutions are constant on the sphere, and each closed form `η` of the degree `dim Q`, which is odd, such that `{η ≠ 0}` is connected, its closure lies in the domain of a chart, and `κ ≠ 0`. -/
def UnionsBetween [Finite τ] (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝒰₀ 𝒰₁ : Set (BldSpace δ)) (Λ₀ Λ₁ : FormSpace δ → ℚ≥0) : Prop :=
  ∀ (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (h : SpherePerturbation R 𝒰₀ Λ₀ 𝒰₁ Λ₁ 𝒰 Λ) (_ : UnionPerturbation 𝒰 Λ) (_ : ∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr) (k : ℕ) (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η) (hk : Odd k) (K : ℝ≥0)
    (hK : ∀ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic → |totalPeriod γ.inv.2.2 - totalPeriod γ.inv.2.1| ≤ K * γ.inv.1.1), finrank ℝ E = k → IsPreconnected {q | η q ≠ 0} → (∃ q₁ : Q, closure {q | η q ≠ 0} ⊆ (chartAt E q₁).source) → ManifoldForm.extDeriv η = 0 → h.kappa hn hR 𝔉 isRise_smoothTransition Θ β hΘ hβ η hη ≠ 0 →
    Weyl.UnionIdentity (h.connFam hn hR 𝔉 isRise_smoothTransition Θ β hΘ hβ η hη L hL (h.kappa hn hR 𝔉 isRise_smoothTransition Θ β hΘ hβ η hη) hk hN hK)
      (h.blockFam hn hR 𝔉 isRise_smoothTransition Θ β hΘ hβ η hη L hL (h.kappa hn hR 𝔉 isRise_smoothTransition Θ β hΘ hβ η hη) hk hN hK) BClass.partsOff

variable [Nonempty Q] [Finite τ] (hcl : ∀ i, ManifoldForm.extDeriv (Θ i) = 0) {𝒟₀ 𝒟₁ : BClass H → ClassData δ} (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁)

include h₀ h₁ in
/-- Between the two perturbations there is a perturbation of the blocks, with a closed form `η` of the degree `dim Q`, such that `{η ≠ 0}` is connected, its closure lies in the domain of a chart, and `κ ≠ 0`. -/
theorem exists_spherePerturbation_kappa : ∃ (𝒰 : Set (BldSpace δ)) (Λ : FormSpace δ → ℚ≥0) (h : SpherePerturbation R (unionU 𝒟₀) (unionΛ 𝒟₀) (unionU 𝒟₁) (unionΛ 𝒟₁) 𝒰 Λ) (k : ℕ) (η : ManifoldForm 𝓘(ℝ, E) Q k) (hη : ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ η),
    UnionPerturbation 𝒰 Λ ∧ (∀ γ : Building H 3 (δ.δ 0).δ, IsSolutionFor 𝒰 Λ γ → SphereZero γ.cr) ∧ Odd k ∧ finrank ℝ E = k ∧ IsPreconnected {q | η q ≠ 0} ∧ (∃ q₁ : Q, closure {q | η q ≠ 0} ⊆ (chartAt E q₁).source) ∧ ManifoldForm.extDeriv η = 0 ∧ h.kappa hn hR 𝔉 isRise_smoothTransition Θ β hΘ hβ η hη ≠ 0 := by
  obtain ⟨𝒟, hD, hI⟩ := exists_markedData_blockInv hn hR h₀ h₁
  have h := hD.spherePerturbation h₀ h₁ (moduliCompact hn δ) (isTameFredholm_rep hn hR).1
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  obtain ⟨C, hC, hCc, hCs⟩ := exists_mem_nhds_isClosed_subset ((chartAt E q₀).open_source.mem_nhds (mem_chart_source E q₀))
  obtain ⟨η, hη, h1, h4, h3, h2⟩ := h.exists_kappa_ne_zero hn hR 𝔉 isRise_smoothTransition Θ β hΘ hβ (k := finrank ℝ E) rfl hC
  exact ⟨_, _, h, _, η, hη, hD.unionPerturbation hI, fun γ hγ => hD.sphere_sphereZero hγ.1 hγ.2, ⟨n - 1, by have := H.dim; omega⟩, rfl, h3, ⟨q₀, (closure_minimal (show {q | η q ≠ 0} ⊆ C from fun q hq => by_contra fun h5 => hq (h4 q h5)) hCc).trans hCs⟩, h1, h2⟩

variable (J) in
/-- **The homology with closed forms does not depend on the perturbation and on the choice of the closed forms in their classes.** Let `𝒟₀`, `𝒟₁` be the data of two perturbations, for the same `J`, `δ`, `R` and frames `𝔉`; let `Θ_i` be finitely many closed forms and `β_i` smooth forms. Let `H₀(t)` be the full Hamiltonian for `𝒟₀` and the forms `Θ_i`, and `H₁(t)` that for `𝒟₁` and the forms `Θ_i + dβ_i`; both satisfy `H(t) H(t) = 0`. Then the homologies of `[H₀(t), ·]` and `[H₁(t), ·]` on the series with the powers `ħ^g`, `g ≥ 0`, are isomorphic as algebras over the series in `t_i`, `ħ` and `T`, by an isomorphism which preserves the parity.

*The hypothesis* `UnionsBetween` is the product formula for the unions of blocks. The bound `K₀` for the periods, the boundary identities, the perturbation of the blocks and the form `η` with `κ ≠ 0` are obtained in the proof.

*What is not stated.* `J`, `δ`, `R` and `𝔉` are the same on both sides. No isomorphism is named. The terms of the constant spheres with three marked points in `H₀(t)` and `H₁(t)` contain only `t_i`, `ħ` and `T`, and are in the centre in the graded sense, so that they do not change the differentials; it is not stated that they are equal. -/
theorem exists_hbarHomologyEquiv_closedForms : ∃ K₀ : ℝ≥0, ∀ K ≥ K₀, ∀ (δ : WeightSequence J), ∃ hK : ∀ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic → |totalPeriod γ.inv.2.2 - totalPeriod γ.inv.2.1| ≤ K * γ.inv.1.1,
    ∀ (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝒟₀ 𝒟₁ : BClass H → ClassData δ) (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
      (_ : UnionsBetween hn 𝔉 L hL hN Θ β hΘ hβ R hR (unionU 𝒟₀) (unionU 𝒟₁) (unionΛ 𝒟₀) (unionΛ 𝒟₁)),
      ((h₀.consistent hn hR).markedHbarHam hn hR 𝔉 L hL hN hK Θ hΘ hcl).IsoOverCoeff
        ((h₁.consistent hn hR).markedHbarHam hn hR 𝔉 L hL hN hK (fun i => Θ i + primD (β i)) (fun i => contMDiffForm_add_primD (hΘ i) (hβ i)) fun i => extDeriv_add_primD (hΘ i) (hβ i) (hcl i)) := by
  obtain ⟨C, hC, hb⟩ := exists_period_bound J
  refine ⟨⟨C, hC⟩, fun K hKC δ => ?_⟩
  have hK : ∀ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic → |totalPeriod γ.inv.2.2 - totalPeriod γ.inv.2.1| ≤ K * γ.inv.1.1 := fun γ hγ => (hb δ γ hγ).trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hKC) γ.area_nonneg)
  refine ⟨hK, fun R hR 𝒟₀ 𝒟₁ h₀ h₁ 𝔉 hU => ?_⟩
  obtain ⟨𝒰, Λ, h, k, η, hη, hP, hs, hk, hd, hc, hch, hcη, hκ⟩ := exists_spherePerturbation_kappa hn hR 𝔉 Θ β hΘ hβ h₀ h₁
  refine ClassIntegrals.withPar_iso _ _ 𝔉.orbPar_eq (fun s₀ g₀ b₀ s₁ g₁ b₁ => ?_) _ _ _ _ _ _
  exact h.isoOverCoeff_closedForms hn hR 𝔉 L hL hN hK (h₀.consistent hn hR) (h₁.consistent hn hR) isRise_smoothTransition Θ β hΘ hβ η hη hk hcl hcη hκ (h.hasLocalBlockProducts hn hR 𝔉 hN Θ β hΘ hβ (h₀.consistent hn hR) (h₁.consistent hn hR) isRise_smoothTransition _ η hη hk) (hU 𝒰 Λ h hP hs k η hη hk K hK hd hc hch hcη hκ) b₀ b₁

variable (J) in
/-- **The independence on the algebra of the source**, if `dλ(v, Jv) ≥ 0` for all `v ∈ ker λ`: the series in `ħ`, the letters `p` and the variables `t_i` whose coefficients are polynomials in the letters `q`. For `pol = True` the coefficients are Laurent polynomials in `T`; then `ω = dλ` is needed. The data, the hypothesis on the unions of blocks and the restrictions are those of `exists_hbarHomologyEquiv_closedForms`. The two Hamiltonians have the series `markedHamiltonian` (`ConsistentPerturbation.markedHbarHam_H`), for each `K`. -/
theorem exists_paperHomologyEquiv_closedForms (hJ : J.DlamNonneg) (pol : Prop) (hpol : pol → H.om = dForm H.lam) : ∃ K₀ : ℝ≥0, ∀ K ≥ K₀, ∀ (δ : WeightSequence J),
    ∃ hK : ∀ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic → |totalPeriod γ.inv.2.2 - totalPeriod γ.inv.2.1| ≤ K * γ.inv.1.1,
    ∀ (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝒟₀ 𝒟₁ : BClass H → ClassData δ) (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
      (_ : UnionsBetween hn 𝔉 L hL hN Θ β hΘ hβ R hR (unionU 𝒟₀) (unionU 𝒟₁) (unionΛ 𝒟₀) (unionΛ 𝒟₁)),
      ∃ (k₀ : ((vars hN (czParity J)).withForms τ fun i => Odd (d i)).AdmP pol (support ((h₀.consistent hn hR).markedHbarHam hn hR 𝔉 L hL hN hK Θ hΘ hcl).H.1))
        (k₁ : ((vars hN (czParity J)).withForms τ fun i => Odd (d i)).AdmP pol (support ((h₁.consistent hn hR).markedHbarHam hn hR 𝔉 L hL hN hK (fun i => Θ i + primD (β i)) (fun i => contMDiffForm_add_primD (hΘ i) (hβ i)) fun i => extDeriv_add_primD (hΘ i) (hβ i) (hcl i)).H.1)),
        (((h₀.consistent hn hR).markedHbarHam hn hR 𝔉 L hL hN hK Θ hΘ hcl).toPOver k₀).IsoOverCoeff
          (((h₁.consistent hn hR).markedHbarHam hn hR 𝔉 L hL hN hK (fun i => Θ i + primD (β i)) (fun i => contMDiffForm_add_primD (hΘ i) (hβ i)) fun i => extDeriv_add_primD (hΘ i) (hβ i) (hcl i)).toPOver k₁) := by
  obtain ⟨C, hC, hb⟩ := exists_period_bound J
  refine ⟨⟨C, hC⟩, fun K hKC δ => ?_⟩
  have hK : ∀ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic → |totalPeriod γ.inv.2.2 - totalPeriod γ.inv.2.1| ≤ K * γ.inv.1.1 := fun γ hγ => (hb δ γ hγ).trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.2 hKC) γ.area_nonneg)
  refine ⟨hK, fun R hR 𝒟₀ 𝒟₁ h₀ h₁ 𝔉 hU => ?_⟩
  obtain ⟨𝒰, Λ, h, k, η, hη, hP, hs, hk, hd, hc, hch, hcη, hκ⟩ := exists_spherePerturbation_kappa hn hR 𝔉 Θ β hΘ hβ h₀ h₁
  refine ClassIntegrals.withPar_iso_WP _ _ 𝔉.orbPar_eq (fun s₀ g₀ b₀ s₁ g₁ b₁ => ?_) _ _ _ _ _ _
  have D := h.isBlockData hn hR 𝔉 L hL hN hK (h₀.consistent hn hR) (h₁.consistent hn hR) isRise_smoothTransition Θ β hΘ hβ η hη hk hcl hcη hκ (h.hasLocalBlockProducts hn hR 𝔉 hN Θ β hΘ hβ (h₀.consistent hn hR) (h₁.consistent hn hR) isRise_smoothTransition _ η hη hk) (hU 𝒰 Λ h hP hs k η hη hk K hK hd hc hch hcη hκ)
  exact ⟨_, _, D.isoOverCoeff_WP_of_select (noConstSphere_ends _) (noConstSphere_ends _) g₀ b₀ g₁ b₁ ((h₀.consistent hn hR).isElementary_toPieces hn hR 𝔉 L hL hN hK Θ hΘ) ((h₁.consistent hn hR).isElementary_toPieces hn hR 𝔉 L hL hN hK _ _)
    ((h₀.consistent hn hR).hasPeriods_toPieces hn hR 𝔉 L hL hN hK Θ hΘ hJ hpol) ((h₁.consistent hn hR).hasPeriods_toPieces hn hR 𝔉 L hL hN hK _ _ hJ hpol) (h.hasPeriods_connFam hn hR 𝔉 L hL hN hK Θ hΘ hJ hpol isRise_smoothTransition β hβ η hη hk _)⟩

variable (J) in
/-- **For contact forms**, `ω = dλ`, every compatible `J` is allowed, and the coefficients are Laurent polynomials in `T`. -/
theorem exists_paperHomologyEquiv_closedForms_contact (hom : H.om = dForm H.lam) : ∃ K₀ : ℝ≥0, ∀ K ≥ K₀, ∀ (δ : WeightSequence J),
    ∃ hK : ∀ γ : Building H 3 (δ.δ 0).δ, γ.IsHolomorphic → |totalPeriod γ.inv.2.2 - totalPeriod γ.inv.2.1| ≤ K * γ.inv.1.1,
    ∀ (R : CRRep δ) (hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions) (𝒟₀ 𝒟₁ : BClass H → ClassData δ) (h₀ : PerturbationData R 𝒟₀) (h₁ : PerturbationData R 𝒟₁) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0))
      (_ : UnionsBetween hn 𝔉 L hL hN Θ β hΘ hβ R hR (unionU 𝒟₀) (unionU 𝒟₁) (unionΛ 𝒟₀) (unionΛ 𝒟₁)),
      ∃ (k₀ : ((vars hN (czParity J)).withForms τ fun i => Odd (d i)).AdmP True (support ((h₀.consistent hn hR).markedHbarHam hn hR 𝔉 L hL hN hK Θ hΘ hcl).H.1))
        (k₁ : ((vars hN (czParity J)).withForms τ fun i => Odd (d i)).AdmP True (support ((h₁.consistent hn hR).markedHbarHam hn hR 𝔉 L hL hN hK (fun i => Θ i + primD (β i)) (fun i => contMDiffForm_add_primD (hΘ i) (hβ i)) fun i => extDeriv_add_primD (hΘ i) (hβ i) (hcl i)).H.1)),
        (((h₀.consistent hn hR).markedHbarHam hn hR 𝔉 L hL hN hK Θ hΘ hcl).toPOver k₀).IsoOverCoeff
          (((h₁.consistent hn hR).markedHbarHam hn hR 𝔉 L hL hN hK (fun i => Θ i + primD (β i)) (fun i => contMDiffForm_add_primD (hΘ i) (hβ i)) fun i => extDeriv_add_primD (hΘ i) (hβ i) (hcl i)).toPOver k₁) :=
  exists_paperHomologyEquiv_closedForms J hn L hL hN Θ β hΘ hβ hcl (J.dlamNonneg_of_contact hom) True fun _ => hom

end Independence

end SFT
