import GWMemoir.P1Prop17
import GWMemoir.P1Prop18

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the nodal targets at nodal points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (properness of
the chart family at nodal points) and Theorem 1.12 (p. 9), for a covering family
`F : P1FinFam` (`GWMemoir.P1Fin2`).

`P1p12NodalNod` (`GWMemoir.P1Prop12`) follows from inverse gluing at limits `P1p15InvLimFam` and
its part with nodal targets `P1p15NodZ` (`p1p15_nod`, `GWMemoir.P1Prop15`).  The first is now
proved on every family whose corner charts have the constraints at `(A e₀, A e₁)`, in particular
on every `F : P1FinFam` (`p1p16_invLim_N`, `p1p17_invLim_T`, `p1p18_invLim_C`).

The part with nodal targets is split according to the targets near the limit: nodal targets
(`P1p19NodZZ`) and glued targets (`P1p19NodZG`), through the closure condition restricted to a
set of targets (`P1p19ClosedOn`).

## Main results

* **`p1p19_invLimFam`**, **`p1p19_invLimFam_fin`**: `P1p15InvLimFam` on every family with the
  corner constraints, and on every `F : P1FinFam`;
* `p1p19_nod`: `P1p12NodalNod F.D` from `P1p15NodZ F.D`;
* `P1p19ClosedOn`, `p1p19_closedOff_iff`: `T4gClosedOff` is the closure condition on the targets
  in `G` together with the one on the targets in the complement of `G`;
* `P1p19NodZZ`, `P1p19NodZG`, **`p1p19_nodZ`**: `P1p15NodZ` from its parts with nodal and with
  glued targets near the limit; witnesses `p1p19_nodZZ_of`, `p1p19_nodZG_of` (from
  `P1p15NodZ`), `p1p19_nodZZ_nil`, `p1p19_nodZG_nil`;
* **`memoir_theorem_1_12_p1_p16`**: Theorem 1.12 with the value `1` on every `F : P1FinFam`, with
  `P1p15NodZ` in place of `P1p12NodalNod`.

Not proved here: `P1p15NodZ` (equivalently `P1p19NodZZ` and `P1p19NodZG`), the closure condition
at nodal points for targets over the nodal strata.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. Inverse gluing at limits on the family -/

section Inv

variable {nN nT nC : ℕ}

/-- **Inverse gluing at limits at the nodal points of the nodal charts**, on every family whose
corner charts have the constraints at `(A e₀, A e₁)`. -/
theorem p1p19_invLimFam (D : P1GData2 nN nT nC)
    (hσ : ∃ e : D.CC₀.s = 2, D.CC₀.σ = ntSig3 ∘ Fin.cast e) : P1p15InvLimFam D :=
  ⟨fun s j => p1p16_invLim_N D s j, fun j => p1p17_invLim_T D j,
    fun s j => p1p18_invLim_C D hσ s j⟩

/-- **Inverse gluing at limits on every covering family `F : P1FinFam`.** -/
theorem p1p19_invLimFam_fin (F : P1FinFam) : P1p15InvLimFam F.D :=
  p1p19_invLimFam F.D F.sig

/-- **`P1p12NodalNod` on every `F : P1FinFam` from its part with nodal targets.** -/
theorem p1p19_nod (F : P1FinFam) (hZ : P1p15NodZ F.D) : P1p12NodalNod F.D :=
  p1p15_nod F (p1p19_invLimFam_fin F) hZ

end Inv

/-! ## 2. The closure condition on a set of targets -/

section On

variable {d : ℝ} {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

/-- **The closure condition on the targets in `G`**: as `T4gClosedOff Ψ Ψ' S U`, for the points
`q'` of `G` near `q`. -/
def P1p19ClosedOn (Φ Φ' : (t4gCat Ob haut).Uniformizer) (S : Set Φ'.O) (U : Set Φ.O)
    (G : Set Φ'.O) : Prop :=
  ∀ q : Φ'.O, q ∉ S → (∀ p : Φ.O, IsEmpty (StableMap.Iso (Φ.obj p).1 (Φ'.obj q).1)) →
    ∀ᶠ q' in 𝓝 q, q' ∈ G → ∀ p ∈ U, IsEmpty (StableMap.Iso (Φ.obj p).1 (Φ'.obj q').1)

variable {Φ Φ' : (t4gCat Ob haut).Uniformizer}

/-- **`T4gClosedOff` is the closure condition on `G` and on its complement.** -/
theorem p1p19_closedOff_iff {S : Set Φ'.O} {U : Set Φ.O} (G : Set Φ'.O) :
    T4gClosedOff Φ Φ' S U ↔ P1p19ClosedOn Φ Φ' S U G ∧ P1p19ClosedOn Φ Φ' S U Gᶜ := by
  constructor
  · intro h
    exact ⟨fun q hq hE => (h q hq hE).mono fun _ h' _ => h',
      fun q hq hE => (h q hq hE).mono fun _ h' _ => h'⟩
  · rintro ⟨h₁, h₂⟩ q hq hE
    filter_upwards [h₁ q hq hE, h₂ q hq hE] with q' h₁' h₂'
    by_cases hG : q' ∈ G
    · exact h₁' hG
    · exact h₂' hG

/-- The closure condition on `G` passes to smaller sets `U`. -/
lemma p1p19_closedOn_anti {S : Set Φ'.O} {U U' : Set Φ.O} {G : Set Φ'.O}
    (h : P1p19ClosedOn Φ Φ' S U G) (hU : U' ⊆ U) : P1p19ClosedOn Φ Φ' S U' G :=
  fun q hq hE => (h q hq hE).mono fun _ h' hG p hp => h' hG p (hU hp)

end On

/-! ## 3. The part with nodal targets, split by the targets near the limit -/

section Split

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **Nodal targets near the limit**: every point `o ∉ V_i` over the nodal strata has an open
neighbourhood `U` with the closure condition `P1p19ClosedOn` for the targets `q ∉ V_{i'}` over the
nodal strata, restricted to the targets `q'` near `q` over the nodal strata. -/
def P1p19NodZZ : Prop :=
  ∀ i i', P1gMeet2 i i' → ∀ o : (p1g2Psi D i).O, o ∉ p1g2V D i → ¬ P1p12Gl D i o →
    ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧ o ∈ U ∧
      P1p19ClosedOn (p1g2Psi D i) (p1g2Psi D i') (p1g2V D i' ∪ {q | P1p12Gl D i' q}) U
        {q | ¬ P1p12Gl D i' q}

/-- **Glued targets near the limit**: as `P1p19NodZZ`, for the glued targets `q'` near `q`. -/
def P1p19NodZG : Prop :=
  ∀ i i', P1gMeet2 i i' → ∀ o : (p1g2Psi D i).O, o ∉ p1g2V D i → ¬ P1p12Gl D i o →
    ∃ U : Set (p1g2Psi D i).O, IsOpen U ∧ o ∈ U ∧
      P1p19ClosedOn (p1g2Psi D i) (p1g2Psi D i') (p1g2V D i' ∪ {q | P1p12Gl D i' q}) U
        {q | P1p12Gl D i' q}

variable {D}

/-- **`P1p15NodZ` from its parts with nodal and with glued targets near the limit.** -/
theorem p1p19_nodZ (hZZ : P1p19NodZZ D) (hZG : P1p19NodZG D) : P1p15NodZ D := by
  intro i i' hm o hV hg
  obtain ⟨U₁, hU₁, ho₁, h₁⟩ := hZZ i i' hm o hV hg
  obtain ⟨U₂, hU₂, ho₂, h₂⟩ := hZG i i' hm o hV hg
  refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨ho₁, ho₂⟩,
    (p1p19_closedOff_iff {q | P1p12Gl D i' q}).2 ⟨?_, ?_⟩⟩
  · exact p1p19_closedOn_anti h₂ inter_subset_right
  · exact p1p19_closedOn_anti h₁ inter_subset_left

/-- **`P1p19NodZZ` follows from `P1p15NodZ`** (it asks no more). -/
theorem p1p19_nodZZ_of (hZ : P1p15NodZ D) : P1p19NodZZ D := fun i i' hm o hV hg => by
  obtain ⟨U, hU, ho, h⟩ := hZ i i' hm o hV hg
  exact ⟨U, hU, ho, ((p1p19_closedOff_iff {q | P1p12Gl D i' q}).1 h).2⟩

/-- **`P1p19NodZG` follows from `P1p15NodZ`** (it asks no more). -/
theorem p1p19_nodZG_of (hZ : P1p15NodZ D) : P1p19NodZG D := fun i i' hm o hV hg => by
  obtain ⟨U, hU, ho, h⟩ := hZ i i' hm o hV hg
  exact ⟨U, hU, ho, ((p1p19_closedOff_iff {q | P1p12Gl D i' q}).1 h).1⟩

/-- **`P1p19NodZZ` on a family without nodal charts.** -/
theorem p1p19_nodZZ_nil (D₀ : P1GData2 0 0 0) : P1p19NodZZ D₀ :=
  p1p19_nodZZ_of (p1p15_nodZ_nil D₀)

/-- **`P1p19NodZG` on a family without nodal charts.** -/
theorem p1p19_nodZG_nil (D₀ : P1GData2 0 0 0) : P1p19NodZG D₀ :=
  p1p19_nodZG_of (p1p15_nodZ_nil D₀)

end Split

/-! ## 4. Theorem 1.12 on the family -/

section Fam

variable (F : P1FinFam)
  (hNN : ∀ s j j', j < j' → P1g2NNZero F.D s j j')
  (hNC : ∀ s j s' j', P1g10NCZero F.D s j s' j')
  (hTT : ∀ j j', j < j' → P1g2TTZero F.D j j')
  (hTC : ∀ j s j', P1g2TCZero F.D j s j')
  (hCC : ∀ s j s' j', P1g2CLt s j s' j' → P1g10CCZero F.D s j s' j')
  (hZ : P1p15NodZ F.D)

variable
  (hT : P1GBTrans F.D (p1fin_transIn F hNN hNC hTT hTC hCC)
    (p1fin_h322 F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ)))
    (p1gbAllB (p1finNN F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ))))
    (p1gbAllG (p1finNN F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ)))))
  (k' : ℕ) (δ' : ℝ)

local notation "IN" => p1fin_transIn F hNN hNC hTT hTC hCC
local notation "H322" => p1fin_h322 F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ))
local notation "NN" => p1finNN F hNN hNC hTT hTC hCC (p1p13_nodal F (p1p19_nod F hZ))
local notation "FB" => p1gbFb F.D (IN) (H322) hT
local notation "H39" => p1gb_proposition_3_39 F.D (IN) (H322) hT
local notation "CV" => p1gbCover F.D (IN) (H322) hT
local notation "C0" => p1gbAll_chartCR (NN)
local notation "CR" => p1gb_crProps F.D (IN) (H322) hT (C0) k' δ'
local notation "EV" => p1inp_evaluation F.D (IN) (H322)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Memoir Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`, with the value `1`** (p. 9), on
every covering family `F : P1FinFam`, as `memoir_theorem_1_12_p1_p12` with `P1p12NodalNod`
replaced by its part with nodal targets `hZ : P1p15NodZ`; inverse gluing at limits is proved
(`p1p19_invLimFam_fin`).  The other inputs are those of `memoir_theorem_1_12_p1_main`: the five
nodal parts of the transitions, `hT : P1GBTrans`, `hor : P1OriModel`, `hN : P1InvNodal`. -/
theorem memoir_theorem_1_12_p1_p16 (τD : P1DiscData)
    (hor : P1OriModel F.D (IN) (H322) (NN) hT k' δ')
    (hN : P1InvNodal F.D (IN) (H322) (NN) hT k' δ') :
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (p1g2TF F.D) (p1g2LF F.D) (FB) (H39) (CV)).polyfold.boundary = ∅ ∧
    P1Value (CR) (p1oriRep F.D (IN) (H322) (NN) hT k' δ' hor) (gwEv (EV) (CV)) τD 1 ∧
      (1 : ℝ) ≠ 0 :=
  memoir_theorem_1_12_p1_p12 F hNN hNC hTT hTC hCC (p1p19_nod F hZ) hT k' δ' τD hor hN

end Fam

end GWMemoir
