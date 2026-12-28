import SFT.Marked.FaceProduct
import SFT.Marked.Coefficients

/-!
# The identity of the faces for the integrals of closed forms

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), Theorem 1.8.1 and 2.2.

* `ConsistentPerturbation.nonempty_classOrientations`: orientations which belong to chosen lists of the ends exist over all classes with good ends.
* `classIntegrals_c_eq_classMeasure`: the integrals in `ConsistentPerturbation.classIntegrals` are the total values of the measures `classMeasure`.
* **`ConsistentPerturbation.faceIdentity_classIntegrals`**: the identity of the faces for these integrals, from the product formula near the pairs of interior solutions and the identity for the words of degree `0`; **`H_mul_H_of_localProduct`**: then `H(t) H(t) = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace MeasureTheory
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.SBLocalization
open EpGroupoid StrongPolyfoldBundle SFT.Perturbation SFT.Orientation

noncomputable section

namespace SFT

open Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

variable {R : CRRep δ} {𝒰 : Set (BldSpace δ)} {Λ : FormSpace δ → ℚ≥0} {hn : 2 ≤ n} {hR : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions}

/-- **Orientations for the lists `L` exist** over all classes with good ends. -/
theorem ConsistentPerturbation.nonempty_classOrientations (h : ConsistentPerturbation R 𝒰 Λ) (𝔉 : OrbitFrames (δ.δ 0) (2 + 0)) (L : Multiset (OrbitsStar H) → List (Good H)) : Nonempty (ClassOrientations R 𝒰 hn hR 𝔉 L) := by
  classical
  have key : ∀ (a : BClass H) (m : ℕ), ∃ o : PtOrientation R hn hR, GoodEnds 𝔉.orbPar a.1.2.2.1 → GoodEnds 𝔉.orbPar a.1.2.2.2 → IsOrOver (indexClassPart R 𝒰 a m) o ∧
      IsListOrientation R hn hR 𝔉 (indexClassPart R 𝒰 a m) ((L a.1.2.2.1).map fun g => some g.1) ((L a.1.2.2.2).map fun g => some g.1) o := fun a m => by
    by_cases hg : GoodEnds 𝔉.orbPar a.1.2.2.1 ∧ GoodEnds 𝔉.orbPar a.1.2.2.2
    · obtain ⟨o, h1, h2⟩ := h.over.exists_orientation_lists hn hR 𝔉 a m hg.1 hg.2 ((L a.1.2.2.1).map fun g => some g.1) ((L a.1.2.2.2).map fun g => some g.1)
      exact ⟨o, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨fun y hy => (orxLocEquiv (isTameFredholm_rep hn hR).2 (hasScPlusSectionsThrough_rep R) y hy).symm (exists_two_orxLoc (isTameFredholm_rep hn hR).2 hy).choose, fun h1 h2 => absurd ⟨h1, h2⟩ hg⟩
  choose o ho using key
  exact ⟨⟨o, fun a m h1 h2 => (ho a m h1 h2).1, fun a m h1 h2 => (ho a m h1 h2).2⟩⟩

variable (h : ConsistentPerturbation R 𝒰 Λ) {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {L : Multiset (OrbitsStar H) → List (Good H)} (hL : ∀ s, AllGood s → (((L s).map fun g => some g.1 : List (OrbitsStar H)) : Multiset (OrbitsStar H)) = s) (hN : H.IsNondegenerate)
  (𝒪 : ClassOrientations R 𝒰 hn hR 𝔉 L) {τ : Type*} {d : τ → ℕ} (Θ : ∀ i, ManifoldForm 𝓘(ℝ, E) Q (d i)) (hΘ : ∀ i, ManifoldForm.ContMDiffForm 𝓘(ℝ, E) ∞ (Θ i))

/-- **The integrals over the classes are the total values of the measures.** -/
theorem classIntegrals_c_eq_classMeasure (a : BClass H) (w : List τ) : (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).c a w = classMeasure h 𝒪 Θ hΘ a w univ := by
  rw [h.classIntegrals_c hn hR 𝔉 L hL hN Θ hΘ a w (𝒪.isOr a _) (𝒪.lists a _)]
  by_cases ha : IsFloorClass 𝔉.orbPar a w.length
  · rw [classMeasure, dif_pos ha, h.partMeasure_univ]; exact dif_pos ha
  · rw [classMeasure, dif_neg ha]; exact dif_neg ha

open Classical in
/-- **The identity of the faces for the integrals of closed forms.** -/
theorem ConsistentPerturbation.faceIdentity_classIntegrals (hcl : ∀ i, ManifoldForm.extDeriv (Θ i) = 0)
    (hloc : ∀ (b : BClass H), b.IsConn → ∀ (eN : GoodEnds 𝔉.orbPar b.1.2.2.1) (eP : GoodEnds 𝔉.orbPar b.1.2.2.2) (w : List τ), b.1.2.1 = w.length → Weyl.MarkedPieces.IsFree (fun i => Odd (d i)) w → ∀ hm : 0 < wordDeg d w,
      ∃ e : ℝ, e ≠ 0 ∧ ∀ a a', LocalProduct h Θ hΘ (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ) 𝒪 b eN eP w hm e a a')
    (h0 : ∀ b : BClass H, b.IsConn → GoodEnds 𝔉.orbPar b.1.2.2.1 → GoodEnds 𝔉.orbPar b.1.2.2.2 → ∀ w : List τ, b.1.2.1 = w.length → Weyl.MarkedPieces.IsFree (fun i => Odd (d i)) w → wordDeg d w = 0 →
      let I := h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ
      ∑ᶠ p : BClass H × BClass H, ∑ S : Finset (Fin w.length), ∑ M : Weyl.PMatch (I.LP p.1) (I.LN p.2) with M.dom.Nonempty ∧ I.joinCls p.1 p.2 M = b,
        (-1 : ℝ) ^ (1 + wordDeg d (Weyl.restrictWord w Sᶜ)) * (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) * (I.faceWeight p.1 p.2 M : ℝ) *
          (I.c p.1 (Weyl.restrictWord w S) * I.c p.2 (Weyl.restrictWord w Sᶜ)) = 0) :
    (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).FaceIdentity d :=
  faceIdentity_of_localProduct h Θ hΘ _ 𝒪 (moduliCompact hn δ) hcl (classIntegrals_c_eq_classMeasure h hL hN 𝒪 Θ hΘ) hloc h0

open Classical in
/-- **`H(t) H(t) = 0`** for finitely many closed forms, from the product formula. -/
theorem ConsistentPerturbation.H_mul_H_of_localProduct [Finite τ] (hcl : ∀ i, ManifoldForm.extDeriv (Θ i) = 0)
    (hloc : ∀ (b : BClass H), b.IsConn → ∀ (eN : GoodEnds 𝔉.orbPar b.1.2.2.1) (eP : GoodEnds 𝔉.orbPar b.1.2.2.2) (w : List τ), b.1.2.1 = w.length → Weyl.MarkedPieces.IsFree (fun i => Odd (d i)) w → ∀ hm : 0 < wordDeg d w,
      ∃ e : ℝ, e ≠ 0 ∧ ∀ a a', LocalProduct h Θ hΘ (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ) 𝒪 b eN eP w hm e a a')
    (h0 : ∀ b : BClass H, b.IsConn → GoodEnds 𝔉.orbPar b.1.2.2.1 → GoodEnds 𝔉.orbPar b.1.2.2.2 → ∀ w : List τ, b.1.2.1 = w.length → Weyl.MarkedPieces.IsFree (fun i => Odd (d i)) w → wordDeg d w = 0 →
      let I := h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ
      ∑ᶠ p : BClass H × BClass H, ∑ S : Finset (Fin w.length), ∑ M : Weyl.PMatch (I.LP p.1) (I.LN p.2) with M.dom.Nonempty ∧ I.joinCls p.1 p.2 M = b,
        (-1 : ℝ) ^ (1 + wordDeg d (Weyl.restrictWord w Sᶜ)) * (-1 : ℝ) ^ shuffleExp d w (Weyl.placeColour S) * (I.faceWeight p.1 p.2 M : ℝ) *
          (I.c p.1 (Weyl.restrictWord w S) * I.c p.2 (Weyl.restrictWord w Sᶜ)) = 0) :
    (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).toPieces.H * (h.classIntegrals hn hR 𝔉 L hL hN Θ hΘ).toPieces.H = 0 :=
  ClassIntegrals.H_mul_H _ (formPar_odd d) (h.faceIdentity_classIntegrals hL hN 𝒪 Θ hΘ hcl hloc h0)

end SFT
