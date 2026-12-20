import GWMemoir.P1CSmInv5
import GWMemoir.P1CSmInv2

/-!
# The inverse of the corner chart map into the smooth chart: the section on the chain

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 and
Lemma 3.17 (pp. 56, 72–74), for the inverse of the chart map `τ_C : C → Ψ_sm` of
`GWMemoir.P1CSmTo1`.

For a target map `T` in the variable `y'` of the first gluing (`GWMemoir.P1CSmInv2`) and
gluing parameters `a₁`, `a₂`, the section of the inverse on `chain3` is assembled from

* `ζ₁ = t4mEta a₁ (p1neZtT a₁ T)` and the section `p1neSec T ζ₁` of `twoSpheres` at the first
  node (the far field and the neck field of `GWMemoir.P1NSmInv17`);
* `ζ₂ = t4mEta a₂ Z₂`, `Z₂(y) = p1cvWT a₁ T (S_{a₁} y)` at the second node;

as **`p1ciSec a₁ a₂ T = p1ciS1 (p1neSec T ζ₁) + p1ciS2 ζ₂`** (`GWMemoir.P1CSmInv4`):

* **`isContSection_p1ciSec`**, **`p1ciSec_matching`**: continuous along `u_c` with matching
  values at the two nodes;
* **`p1ciSec_sig`**: it vanishes at `A(e₀)` and `A(e₁)` when `T` fixes `e₀` and `e₁`;
* **`p1ciSec_isRep`**: the sum of the two transfers of representatives of `p1neSec T ζ₁` and
  `ζ₂` represents it;
* **`p1ciSec_mem_Eu`**: for the stabilization points `A(e₀)`, `A(e₁)` of `C`, that sum lies in
  `E_c = ntEu C`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Continuous sections of the chain from their components -/

section Cont

/-- **A section of `chain3` is continuous along `u_c`** when its component on `A` is continuous
along the identity and those on the ghosts `B`, `C` are continuous. -/
lemma p1ci_isContSection {η : Section E2 chain3.X}
    (hA : ∀ z, ContinuousAt (fun y => tangentCoordChange 𝓘(ℝ, E2) y z y
      (η (NTSph.comp chain3.k 0 y))) z)
    (hB : Continuous fun y => η (NTSph.comp chain3.k 1 y))
    (hC : Continuous fun y => η (NTSph.comp chain3.k 2 y)) :
    IsContSection ntCentre3.fold η := by
  intro x
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp x
  refine ((NTSph.isOpenEmbedding_comp chain3.k v).continuousAt_iff).1 ?_
  rcases p1cec_fin3 v with rfl | rfl | rfl
  · simp only [Function.comp_def, p1cs_fold_A]
    exact hA z
  · refine hB.continuousAt.congr (Eventually.of_forall fun y => ?_)
    simp only [Function.comp_def, p1cec_fold_ghost (v := 1) (by decide)]
    rw [tangentCoordChange_self (mem_extChartAt_source _)]
  · refine hC.continuousAt.congr (Eventually.of_forall fun y => ?_)
    simp only [Function.comp_def, p1cec_fold_ghost (v := 2) (by decide)]
    rw [tangentCoordChange_self (mem_extChartAt_source _)]

/-- **The field of the second neck is continuous**, for `T` continuous with
`1 + ⟪c, T⟫ ≠ 0`. -/
theorem continuous_p1cvWT (a₁ : ℂ) {T : S2 → S2} (hT : Continuous T)
    (hmar : ∀ y, T y ∈ p1NLocImg y) : Continuous (p1cvWT a₁ T) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  by_cases hy : p1nsHt y₀ < 1 / 2
  · have hev : ∀ᶠ y in 𝓝 y₀, p1nsHt y < 1 / 2 :=
      contMDiff_p1nsHt.continuous.continuousAt.eventually_lt continuousAt_const hy
    refine (continuousAt_const (y := (0 : E2))).congr (EventuallyEq.symm ?_)
    filter_upwards [hev] with y hy'
    have h0 : p1neTh' y = 0 := p1nsCut_eq_zero (by norm_num) hy'.le
    rw [p1cvWT, h0, mul_zero, zero_smul]
  · have hm : 1 / 2 ≤ p1nsHt y₀ := not_lt.1 hy
    have hT0 := p1ne_T_ne (hmar y₀) hm
    have hφT : ContinuousAt (fun y => extChartAt 𝓘(ℝ, E2) (pt 2 : S2) (T y)) y₀ :=
      (continuousAt_extChartAt' (p1ng_mem_source hT0)).comp hT.continuousAt
    have hθ₂ : Continuous fun y => p1csTh1 ((p1tsS a₁).symm y) :=
      (contMDiff_p1nsCut _ _).continuous.comp (p1tsS a₁).symm.continuous
    have hθ : Continuous p1neTh' := (contMDiff_p1nsCut _ _).continuous
    exact ((hθ₂.mul hθ).continuousAt).smul hφT

end Cont

/-! ## 2. The section -/

section Sec

variable (a₁ a₂ : ℂ) (T : S2 → S2)

/-- The section of the first node, `t4mEta a₁ (p1neZtT a₁ T)`. -/
abbrev p1ciZ1 : Section E2 twoSpheres := t4mEta stdCutoff a₁ (p1neZtT a₁ T)

/-- The field of the second neck in the glued variable: `Z₂(y) = p1cvWT a₁ T (S_{a₁} y)`. -/
def p1ciZ2f (y : S2) : E2 := p1cvWT a₁ T (p1tsS a₁ y)

/-- The section of the second node, `t4mEta a₂ Z₂`. -/
abbrev p1ciZ2 : Section E2 twoSpheres := t4mEta stdCutoff a₂ (p1ciZ2f a₁ T)

/-- **The section of the inverse on `chain3`**: `p1ciS1 (p1neSec T ζ₁) + p1ciS2 ζ₂`. -/
def p1ciSec : Section E2 chain3.X :=
  p1ciS1 (p1neSec T (p1ciZ1 a₁ T)) + p1ciS2 (p1ciZ2 a₁ a₂ T)

variable {a₁ a₂ T}

lemma p1ciSec_A (y : S2) :
    p1ciSec a₁ a₂ T (NTSph.comp chain3.k 0 y) = p1neSec T (p1ciZ1 a₁ T) (Sum.inl y) := by
  change p1neSec T (p1ciZ1 a₁ T) (Sum.inl y) + 0 = _
  rw [add_zero]

lemma p1ciSec_B (y : S2) :
    p1ciSec a₁ a₂ T (NTSph.comp chain3.k 1 y) =
      p1nsChit y • p1ciZ1 a₁ T (Sum.inr y) +
        (1 - p1nsChit y) • p1ciZ2 a₁ a₂ T (Sum.inl (gwIso_R y)) := by
  change p1nsChit y • p1neSec T (p1ciZ1 a₁ T) (Sum.inr y) + _ = _
  rw [p1neSec_inr]
  rfl

lemma p1ciSec_C (y : S2) :
    p1ciSec a₁ a₂ T (NTSph.comp chain3.k 2 y) = p1ciZ2 a₁ a₂ T (Sum.inr y) := by
  change (0 : E2) + _ = _
  rw [zero_add]
  rfl

/-- **The section is continuous along `u_c`**, for `T` continuous with `1 + ⟪c, T⟫ ≠ 0` and
`ζ₁`, `ζ₂` continuous. -/
theorem isContSection_p1ciSec (hT : Continuous T) (hmar : ∀ y, T y ∈ p1NLocImg y)
    (hζ₁ : Continuous (p1ciZ1 a₁ T)) (hζ₂ : Continuous (p1ciZ2 a₁ a₂ T)) :
    IsContSection ntCentre3.fold (p1ciSec a₁ a₂ T) := by
  have hS := isContSection_p1neSec hT hmar hζ₁
  refine p1ci_isContSection (fun z => ?_) ?_ ?_
  · have h := (Topology.IsOpenEmbedding.inl.continuousAt_iff).2 (hS (Sum.inl z))
    refine h.congr (Eventually.of_forall fun y => ?_)
    change tangentCoordChange 𝓘(ℝ, E2) y z y (p1neSec T (p1ciZ1 a₁ T) (Sum.inl y)) =
      tangentCoordChange 𝓘(ℝ, E2) y z y (p1ciSec a₁ a₂ T (NTSph.comp chain3.k 0 y))
    rw [p1ciSec_A]
  · simp only [p1ciSec_B]
    have hc : Continuous p1nsChit := (contMDiff_p1nsCut _ _).continuous
    exact (hc.smul (hζ₁.comp continuous_inr)).add ((continuous_const.sub hc).smul
      (hζ₂.comp (continuous_inl.comp gwIso_R.continuous)))
  · simp only [p1ciSec_C]
    exact hζ₂.comp continuous_inr

/-- **Matching values at the two nodes**, for `ζ₁`, `ζ₂` matching. -/
theorem p1ciSec_matching (hm₁ : IsMatchingSection twoSpheres (p1ciZ1 a₁ T))
    (hm₂ : IsMatchingSection twoSpheres (p1ciZ2 a₁ a₂ T)) :
    IsMatchingSection chain3.X (p1ciSec a₁ a₂ T) := by
  have hn : s(Sum.inl (pt 2), Sum.inr (pt 2)) ∈ twoSpheres.nodes := mem_singleton _
  have e1 := p1neSec_matching (T := T) hm₁ _ _ hn
  have e2 := hm₂ _ _ hn
  have hc1 : p1nsChit (pt 2) = 1 := p1nsChit_one (by rw [p1nsHt_pt2]; norm_num)
  have hc0 : p1nsChit (-pt 2) = 0 := p1nsChit_zero (by rw [p1nsHt_neg_two]; norm_num)
  have vA : p1ciSec a₁ a₂ T (NTSph.comp 2 0 (pt 2)) = p1neSec T (p1ciZ1 a₁ T) (Sum.inl (pt 2)) :=
    p1ciSec_A (pt 2)
  have vB : p1ciSec a₁ a₂ T (NTSph.comp 2 1 (pt 2)) = p1neSec T (p1ciZ1 a₁ T) (Sum.inr (pt 2)) := by
    rw [show NTSph.comp 2 1 (pt 2) = NTSph.comp chain3.k 1 (pt 2) from rfl, p1ciSec_B, hc1,
      one_smul, sub_self, zero_smul, add_zero, p1neSec_inr]
  have vB' : p1ciSec a₁ a₂ T (NTSph.comp 2 1 (-pt 2)) = p1ciZ2 a₁ a₂ T (Sum.inl (pt 2)) := by
    rw [show NTSph.comp 2 1 (-pt 2) = NTSph.comp chain3.k 1 (-pt 2) from rfl, p1ciSec_B, hc0,
      zero_smul, zero_add, sub_zero, one_smul, gwIso_R_neg_pt2]
  have vC : p1ciSec a₁ a₂ T (NTSph.comp 2 2 (pt 2)) = p1ciZ2 a₁ a₂ T (Sum.inr (pt 2)) :=
    p1ciSec_C (pt 2)
  intro x y hxy
  rw [chain3_nodes] at hxy
  rcases hxy with h | h
  · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [vA, vB]; exact e1
    · rw [vA, vB]; exact e1.symm
  · have h' : s(x, y) = s(NTSph.comp 2 1 (-pt 2), NTSph.comp 2 2 (pt 2)) := h
    rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [vB', vC]; exact e2
    · rw [vB', vC]; exact e2.symm

/-- **The section vanishes at `A(eₗ)`** (`l = 0, 1`) when `T` fixes `eₗ`. -/
theorem p1ciSec_sig (l : Fin 2) (hT : T (pt (Fin.castSucc l)) = pt (Fin.castSucc l)) :
    p1ciSec a₁ a₂ T (ntSig3 l) = 0 := by
  have hh : p1nsHt (pt (Fin.castSucc l)) = 0 := by
    fin_cases l
    · rw [p1nsHt_eq]; simp [pt]
    · exact p1nsHt_pt1
  have h0 : p1neTh (pt (Fin.castSucc l)) = 0 :=
    p1nsCut_eq_zero (by norm_num) (by rw [hh]; norm_num)
  change p1ciSec a₁ a₂ T (NTSph.comp chain3.k 0 (pt (Fin.castSucc l))) = 0
  rw [p1ciSec_A, p1neSec_inl, p1neFarT, hT, p1NLocInv_self, h0, smul_zero, zero_smul, add_zero]

end Sec

/-! ## 3. The representatives and `E_c` -/

section Eu

variable {C : NTChart chain3 ntCentre3} {a₁ a₂ : ℂ} {T : S2 → S2}

/-- **The two transfers represent the section**: `Tr₁ v₁ + Tr₂ v₂` represents `p1ciSec a₁ a₂ T`
for `v₁` representing `p1neSec T ζ₁` in `p1NAtlas (p1csA1 C)` and `v₂` representing `ζ₂` in the
constant atlas of `p1csA2 C`. -/
theorem p1ciSec_isRep {v₁ : (blocks (p1ciA1 C) C.δ C.h0 C.hmono) 0}
    {v₂ : (blocks (p1ciA2 C) C.δ C.h0 C.hmono) 0}
    (hv₁ : IsRep (A := p1ciA1 C) (p1neSec T (p1ciZ1 a₁ T)) v₁)
    (hv₂ : IsRep (A := p1ciA2 C) (p1ciZ2 a₁ a₂ T) v₂) :
    IsRep (A := C.ntAtlas) (p1ciSec a₁ a₂ T) (p1ciTr1 C 0 v₁ + p1ciTr2 C 0 v₂) :=
  (p1ciTr1_isRep hv₁).add (p1ciTr2_isRep hv₂)

/-- **The vector lies in `E_c`**, for the stabilization points `A(e₀)`, `A(e₁)` of `C`. -/
theorem p1ciSec_mem_Eu (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
    (hT : Continuous T) (hmar : ∀ y, T y ∈ p1NLocImg y)
    (hT0 : T (pt 0) = pt 0) (hT1 : T (pt 1) = pt 1)
    (hζ₁ : Continuous (p1ciZ1 a₁ T)) (hζ₂ : Continuous (p1ciZ2 a₁ a₂ T))
    (hm₁ : IsMatchingSection twoSpheres (p1ciZ1 a₁ T))
    (hm₂ : IsMatchingSection twoSpheres (p1ciZ2 a₁ a₂ T))
    {v₁ : (blocks (p1ciA1 C) C.δ C.h0 C.hmono) 0} {v₂ : (blocks (p1ciA2 C) C.δ C.h0 C.hmono) 0}
    (hv₁ : IsRep (A := p1ciA1 C) (p1neSec T (p1ciZ1 a₁ T)) v₁)
    (hv₂ : IsRep (A := p1ciA2 C) (p1ciZ2 a₁ a₂ T) v₂) :
    p1ciTr1 C 0 v₁ + p1ciTr2 C 0 v₂ ∈ ntEu C := by
  obtain ⟨e, he⟩ := hσ
  refine (mem_ntEu_iff C).2 ⟨_, isContSection_p1ciSec hT hmar hζ₁ hζ₂,
    p1ciSec_matching hm₁ hm₂, p1ciSec_isRep hv₁ hv₂, fun l => ?_⟩
  have h2 : ∀ l' : Fin 2, p1ciSec a₁ a₂ T (ntSig3 l') = 0 := by
    intro l'
    fin_cases l'
    · exact p1ciSec_sig 0 hT0
    · exact p1ciSec_sig 1 hT1
  rw [he, Function.comp_apply]
  exact h2 _

end Eu

end GWMemoir
