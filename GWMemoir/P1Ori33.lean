import GWMemoir.P1Ori20
import GWMemoir.P1Ori23
import GWMemoir.P1Ori32

/-!
# The orientation input on the covering families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101) and Theorem 1.12 (p. 9), for the families `F : P1FinFam` with the bundle transitions `T`
as data.

The complex structure on the fibres is `ζ ↦ -ζ ∘ j`, that is `-p1ohJA` (`GWMemoir.P1Ori22`), for
which the operators of the smooth chart are complex linear with `J_T = j ⊕ C_ξ⁻¹ j C_ξ`.

* `p1ordT.p1ok_glued_iff_nodal`, `p1ordT.p1okNodal_nil`: the statements of `GWMemoir.P1Ori32` with
  explicit transitions;
* `p1okJF`: the structures `-p1ohJA`; `p1okJF_sm`; `p1okJF_cx`: the transitions commute with them
  if they commute with `p1ohJA`; `p1okJF_mor`: then so do the fibre maps of the morphisms;
* `p1okCxF`: the complex structures over the smooth chart in the model of `F`;
* **`p1ok_glued_fam`**: `p1ordT.P1ohGlued` on `F` is `p1ordT.P1okNodal` for `p1okCxF`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Polyfold

noncomputable section

namespace GWMemoir

p1ord_translate GWMemoir.p1ok_glued_iff_nodal GWMemoir.p1okNodal_nil

section Fam

variable (F : P1FinFam)
  (hNN : ∀ s j j', j < j' → P1g2NNZero F.D s j j')
  (hNC : ∀ s j s' j', P1g10NCZero F.D s j s' j')
  (hTT : ∀ j j', j < j' → P1g2TTZero F.D j j')
  (hTC : ∀ j s j', P1g2TCZero F.D j s j')
  (hCC : ∀ s j s' j', P1g2CLt s j s' j' → P1g10CCZero F.D s j s' j')
  (hZ : P1p15NodZ F.D)

local notation "IN" => p1fin_transIn F hNN hNC hTT hTC hCC
local notation "H322" => p1fin_h322 F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ))
local notation "NN" => p1finNN F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ))

/-- **`J_i(x) ζ = -ζ ∘ j`** on every fibre of the nodal data of `F`. -/
def p1okJF : ∀ i (x : (p1gbΨ F.D (IN) (H322) i).O),
    (p1gbAllB (NN) i).rep.L x →L[ℝ] (p1gbAllB (NN) i).rep.L x :=
  fun i x => -p1ohJA F.CF (IN) (H322) F.hrN F.hrT F.hrC i x

theorem p1okJF_sm (y v) : p1okJF F hNN hNC hTT hTC hCC hZ .sm y v =
    -((1 : ℝ) • p1ordJL F.D (IN) (H322) y v) := by
  rw [one_smul]
  rfl

variable
  (T : MBCocycle (p1gbΨ F.D (p1fin_transIn F hNN hNC hTT hTC hCC)
    (p1fin_h322 F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ))))
    (p1gbAllB (p1finNN F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ)))))
  (hTr : P1ordTrans F.D (p1fin_transIn F hNN hNC hTT hTC hCC)
    (p1fin_h322 F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ)))
    (p1gbAllB (p1finNN F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ))))
    (p1gbAllG (p1finNN F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ)))) T)
  (k' : ℕ) (δ' : ℝ)

/-- The transitions commute with `ζ ↦ -ζ ∘ j` if they commute with `ζ ↦ ζ ∘ j`. -/
theorem p1okJF_cx (hJ : P1Bu1CxFor (p1ohJA F.CF (IN) (H322) F.hrN F.hrT F.hrC) T) :
    P1Bu1CxFor (p1okJF F hNN hNC hTT hTC hCC hZ) T := by
  refine ⟨fun i x v => ?_, fun i j x y h v => ?_⟩
  · change -(p1ohJA F.CF (IN) (H322) F.hrN F.hrT F.hrC i x)
      (-(p1ohJA F.CF (IN) (H322) F.hrN F.hrT F.hrC i x) v) = -v
    rw [map_neg, neg_neg]
    exact hJ.1 i x v
  · refine (map_neg (T.T i j x y) _).trans ?_
    exact congrArg Neg.neg (hJ.2 i j x y h v)

/-- **The morphisms of the model of `F` have fibre maps which are complex linear** for
`J_K ζ = -ζ ∘ j`. -/
theorem p1okJF_mor (hJ : P1Bu1CxFor (p1ohJA F.CF (IN) (H322) F.hrN F.hrT F.hrC) T) :
    p1ordT.P1ohMorK F.D (IN) (H322) (NN) T hTr (p1okJF F hNN hNC hTT hTC hCC hZ) :=
  p1ordT.p1ohJK_mor F.D (IN) (H322) (NN) T hTr _ (p1okJF_cx F hNN hNC hTT hTC hCC hZ T hJ)

/-- **The complex structures over the smooth chart in the model of `F`.** -/
abbrev p1okCxF := p1ordT.p1okCxSm F.D (IN) (H322) (NN) T hTr k' δ'
  (p1okJF F hNN hNC hTT hTC hCC hZ) 1 (one_mul 1) (p1okJF_sm F hNN hNC hTT hTC hCC hZ)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The orientation input on a covering family** is an orientation over the glued points of the
nodal charts, compatible with the complex orientation at the smooth points of `O_sm`. -/
theorem p1ok_glued_fam : p1ordT.P1ohGlued F.D (IN) (H322) (NN) T hTr k' δ' ↔
    p1ordT.P1okNodal F.D (IN) (H322) (NN) T hTr k' δ'
      (p1okCxF F hNN hNC hTT hTC hCC hZ T hTr k' δ') :=
  p1ordT.p1ok_glued_iff_nodal F.D (IN) (H322) (NN) T hTr k' δ' _ _

end Fam

end GWMemoir
