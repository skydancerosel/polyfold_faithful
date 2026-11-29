import GWMemoir.S2BlkTransfer

/-!
# Bullet (2) of Proposition 4.23 for the section at `u = id` in a second atlas

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Proposition 4.23 (2)
(p. 118), on `sphere3`, `Q = S²`, at `u = id`.  For sc-isomorphisms `I`, `K` the level maps of
the conjugate `K ∘ s2F ∘ I⁻¹` are `K_m ∘ (s2F)_m ∘ I_m⁻¹` on every level (`s2F` is sc-smooth on
the whole section space), so they are `C^∞`, and bullet (2) holds on every subset.

* `contDiff_levelMap_s2F_conj`: the level maps of the conjugate are `C^∞`;
* **`prop_4_23_2_s2F_conj`**: bullet (2) of Proposition 4.23 for the conjugate on `I(ball)`;
* **`s2_transfer_4_23_2`**: `GWMemoir.s2_transfer` together with bullet (2).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

variable (J : AlmostComplexStructure E2 S2) {A B : SectionAtlas (E := E2) sphere3 ncMU}
  (hA : DiscsInCharts A) (hB : DiscsInCharts B) (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- The level maps of `K ∘ s2F ∘ I⁻¹` are `C^∞`. -/
theorem contDiff_levelMap_s2F_conj (I : ScIso (s2SecSc hA δ h0 hmono) (s2SecSc hB δ h0 hmono))
    (K : ScIso (s2FibSc J hA δ h0 hmono) (s2FibSc J hB δ h0 hmono)) (m : ℕ) :
    ContDiff ℝ ∞ (levelMap (scIsoConjMap I K (s2F J hA G δ h0 hmono)) m) := by
  have hf := isScSmooth_s2F J hA G δ h0 hmono 0
  have e : levelMap (scIsoConjMap I K (s2F J hA G δ h0 hmono)) m = fun x =>
      K m (levelMap (s2F J hA G δ h0 hmono) m ((I m).symm x)) :=
    funext fun x => levelMap_conj I K hf (by simp)
  rw [e]
  exact (K m : (s2FibSc J hA δ h0 hmono) m →L[ℝ] (s2FibSc J hB δ h0 hmono) m).contDiff.comp
    ((contDiff_levelMap_s2F J hA G δ h0 hmono m).comp
      ((I m).symm : (s2SecSc hB δ h0 hmono) m →L[ℝ] (s2SecSc hA δ h0 hmono) m).contDiff)

/-- **Bullet (2) of Proposition 4.23, p. 118, for `K ∘ s2F ∘ I⁻¹` on `I(ball)`.** -/
theorem prop_4_23_2_s2F_conj (I : ScIso (s2SecSc hA δ h0 hmono) (s2SecSc hB δ h0 hmono))
    (K : ScIso (s2FibSc J hA δ h0 hmono) (s2FibSc J hB δ h0 hmono)) :
    ∀ m : ℕ, ∃ r > 0, ∀ a : (s2SecSc hB δ h0 hmono) m,
      (s2SecSc hB δ h0 hmono).toBase m a ∈ (⊥ : Submodule ℝ ((s2SecSc hB δ h0 hmono) 0)) →
      ‖(s2SecSc hB δ h0 hmono).toBase m a‖ < r →
      ContDiffOn ℝ 1 (fun η : (s2SecSc hB δ h0 hmono).levelSub ⊤ m =>
        levelMap (scIsoConjMap I K (s2F J hA G δ h0 hmono)) m (a + η))
        {η | a + (η : (s2SecSc hB δ h0 hmono) m) ∈
          (s2SecSc hB δ h0 hmono).lvlSet ((I 0).symm ⁻¹' ball 0 (s2Rad J A)) m} :=
  ncLoc_prop_4_23_2 (contDiff_levelMap_s2F_conj J hA hB G δ h0 hmono I K)

/-- **`f_u` at `u = id` in a second atlas, with bullet (2) of Proposition 4.23**: the statement
of `GWMemoir.s2_transfer`, and bullet (2) of Proposition 4.23 for `K ∘ s2F ∘ I⁻¹` on `I(ball)`. -/
theorem s2_transfer_4_23_2 :
    ∃ (I : ScIso (s2SecSc hA δ h0 hmono) (s2SecSc hB δ h0 hmono))
      (K : ScIso (s2FibSc J hA δ h0 hmono) (s2FibSc J hB δ h0 hmono)),
      (∀ (η : Section E2 sphere3) (v : (s2SecSc hA δ h0 hmono) 0),
        IsRep η v.1 → IsRep (A := B) η (I 0 v).1) ∧
      (∀ (ξ : Form E2 sphere3) (v : (s2FibSc J hA δ h0 hmono) 0),
        IsFormRep ξ v.1 → IsFormRep (A := B) ξ (K 0 v).1) ∧
      IsOpen ((I 0).symm ⁻¹' ball 0 (s2Rad J A)) ∧ (0 : (s2SecSc hB δ h0 hmono) 0) ∈
        (I 0).symm ⁻¹' ball 0 (s2Rad J A) ∧
      (∀ w ∈ (I 0).symm ⁻¹' ball 0 (s2Rad J A), ∃ η : Section E2 sphere3,
        IsContSection ncMU η ∧ IsRep (A := B) η w.1 ∧
        IsFormRep (A := B) (s2Fu J ncMU η) (scIsoConjMap I K (s2F J hA G δ h0 hmono) w).1) ∧
      IsScSmooth ((I 0).symm ⁻¹' ball 0 (s2Rad J A)) (scIsoConjMap I K (s2F J hA G δ h0 hmono)) ∧
      Prop_4_25 ((I 0).symm ⁻¹' ball 0 (s2Rad J A)) (scIsoConjMap I K (s2F J hA G δ h0 hmono))
        ⊥ ⊤ ∧
      ∀ m : ℕ, ∃ r > 0, ∀ a : (s2SecSc hB δ h0 hmono) m,
        (s2SecSc hB δ h0 hmono).toBase m a ∈ (⊥ : Submodule ℝ ((s2SecSc hB δ h0 hmono) 0)) →
        ‖(s2SecSc hB δ h0 hmono).toBase m a‖ < r →
        ContDiffOn ℝ 1 (fun η : (s2SecSc hB δ h0 hmono).levelSub ⊤ m =>
          levelMap (scIsoConjMap I K (s2F J hA G δ h0 hmono)) m (a + η))
          {η | a + (η : (s2SecSc hB δ h0 hmono) m) ∈
            (s2SecSc hB δ h0 hmono).lvlSet ((I 0).symm ⁻¹' ball 0 (s2Rad J A)) m} := by
  obtain ⟨I, K, h1, h2, h3, h4, h5, h6, h7⟩ := s2_transfer J hA hB G δ h0 hmono
  exact ⟨I, K, h1, h2, h3, h4, h5, h6, h7, prop_4_23_2_s2F_conj J hA hB G δ h0 hmono I K⟩

end GWMemoir
