import GWMemoir.P1Kd2
import GWMemoir.P1Kd5
import GWMemoir.P1Kd10
import GWMemoir.P1Kd16
import GWMemoir.P1Kb8

/-!
# The bundles with forms over the charts on the chain: all pairs

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), Theorem 2.55 (pp. 57–60) and §2.6, for the bundles of `(0,1)`-forms.

The bundles with forms over a chart on the chain and over any other chart are locally comparable at
every pair of isomorphic objects; the local strong bundle isomorphisms are the pull-back of the
`(0,1)`-forms along the unique isomorphisms. At the objects without nodes the comparison is composed
through the charts at smooth centres, and for two charts on the chain at the objects with one node
through the charts at the nodal centres and at the triple points.

* **`P1kdRc C hσ h1 r`**, `P1kdRc.mono`, **`p1kd17_exists_rad`**: the bound of the radius for the
  charts on the chain;
* **`p1kd_CN`**, **`p1kd_CT`**: a chart on the chain and a chart at a nodal centre, at a triple
  point;
* **`p1kd_CC`**: two charts on the chain, through bundle charts which cover the objects with exactly
  one node.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The bound of the radius -/

section Rad

variable (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1)

/-- **The bound of the radius for the bundles with forms over the charts on the chain**: for the
comparison with the charts at smooth centres, and for two charts on the chain at the objects with
two nodes. -/
structure P1kdRc (r : ℝ) : Prop where
  sm : P1kdRad C r
  buc : P1bucRad C hσ h1 r
  two : ∀ (D D' : P1hhDat) (F : P1hzFit C D.r) (F' : P1hzFit C D'.r) (h : P1hhOK C D)
    (h' : P1hhOK C D'), D.r ≤ r → D'.r ≤ r → D'.lab ≠ Equiv.swap 0 1 * D.lab →
    ∀ (q : (p1kdB F h).O) (q' : (p1kdB F' h').O), (ULift.down q).1.1.1 = 0 →
      (ULift.down q).1.1.2 = 0 →
      Nonempty ((p1hhObj h (ULift.down q)).Iso (p1hhObj h' (ULift.down q'))) →
      P1zbLocAt (p1kdB F h) (p1kdB F' h') q q'

variable {C hσ h1}

lemma P1kdRc.mono {r r' : ℝ} (h : P1kdRc C hσ h1 r) (hr : r' ≤ r) : P1kdRc C hσ h1 r' where
  sm := h.sm.mono hr
  buc := h.buc.mono hr
  two D D' F F' k k' hD hD' := h.two D D' F F' k k' (hD.trans hr) (hD'.trans hr)

/-- **The bound holds for all small radii.** -/
theorem p1kd17_exists_rad (hL : C.L = p1NLoc) {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw) :
    ∃ r > 0, P1kdRc C hσ h1 r := by
  obtain ⟨r₁, hr₁, H₁⟩ := p1kd_exists_rad hL hσ
  obtain ⟨As, hAs, -⟩ := p1brc14_exists_atlas
  obtain ⟨r₂, hr₂, H₂⟩ := p1buc17_exists_rad₀ C hσ h1 hAs
  obtain ⟨r₃, hr₃, H₃⟩ := p1kd5_locAt hσ h1 hL hW
  have k1 : min r₁ (min r₂ r₃) ≤ r₁ := min_le_left _ _
  have k2 : min r₁ (min r₂ r₃) ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
  have k3 : min r₁ (min r₂ r₃) ≤ r₃ := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), H₁.mono k1, H₂.mono k2,
    fun D D' F F' h h' hD hD' hl => H₃ D D' F F' h h' (hD.trans k3) (hD'.trans k3) hl
      (H₂.mono (hD.trans k2)) (H₂.mono (hD'.trans k2))⟩

end Rad

/-! ## 2. A chart on the chain and a chart at a nodal centre -/

section CN

variable {CT : NTChart sphTree2 ntCentre2} {C₀ : NTChart chain3 ntCentre3} (hle : P1NBLe CT)
  (hE : P1TripObjE0 CT) (hEc : P1TripEc CT) (hT1 : ∀ j, (ntA2 CT).s0 j = 1)

set_option hygiene false in
local notation "CC" => p1gCC C₀ CT

variable {D : P1hhDat} (F : P1hzFit CC D.r) (h : P1hhOK CC D)
  (hσ : ∃ e : (CC).s = 2, (CC).σ = ntSig3 ∘ Fin.cast e) {κw Dw : ℝ} (hW : P1ndtWt CT.δ κw Dw)
  (hr : P1hwRad CC F.h1 D.r) (hrc : P1kdRad CC D.r)
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (CT.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hs : p1hhOb CC isCutoff_stdCutoff h ⊆ ⋃ i, Ob i)

section N

variable {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hB : IsStdNeck B}
  {hDB : P1NDense hB CT.δ CT.h0 CT.hmono} {hGC : GlueCharts B} {hσD : P1NSigDisc B}
  {D' : P1hfDat} (F' : P1htFit (A := B) CT.δ D'.r) (hsB : ∀ j, B.s0 j = 1)
  (h' : P1hfOK hB CT.δ CT.h0 CT.hmono hDB D')
  (hN' : P1hkNeck hB CT.δ CT.h0 CT.hmono hDB D'.r) (hRN : P1kaRd hB CT.δ CT.h0 CT.hmono hDB D'.r)
  (hR : P1kdRn CC F.h1 hB hDB D.r) (hR' : P1kdRn CC F.h1 hB hDB D'.r)
  {ι' : Type} {Ob' : ι' → Set (StableMap omS2 3 3 (CT.δ 0))}
  {haut' : ∀ α ∈ ⋃ i, Ob' i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hsub : p1hfOb hB CT.δ CT.h0 CT.hmono hDB hGC hσD CT.hδ0 isCutoff_stdCutoff h' ⊆ ⋃ i, Ob' i)

include hle hE hEc hT1 hσ hW hr hrc hN' hRN hR hR' in
/-- **A chart on the chain and a chart at a nodal centre**: the bundles with forms are comparable at
every pair of isomorphic objects, for all twists. -/
theorem p1kd_CN : P1zbLoc (p1hzBd F h haut hs).toB (p1htBd (haut := haut') F' h' hsB hsub).toB := by
  change P1zbLoc (p1kdB F h) (p1ka7B hGC hσD CT.hδ0 F' h')
  intro q z hi
  by_cases hq : (ULift.down q).1.1.1 = 0 ∨ (ULift.down q).1.1.2 = 0
  · exact p1kd16_locAt_CN hle hE hEc hT1 F h F' h' hσ hsB CT.hδ hW hr.snd hN' hR hR' q z hq hi
  · obtain ⟨h₁, h₂⟩ := not_or.1 hq
    exact p1kb_loc_of_sm CT.h0 CT.hmono (p1kd_sm F h hσ hrc) (p1ka7_sm F' hsB h' hRN)
      (p1hhObj_genus h _) (p1hv9_nodes h _ h₁ h₂) (p1hhObj_class h _) hi

end N

section T

variable {D' : P1hgDat} (F' : P1hyFit CT D')
  (h' : P1hgOK (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) D')
  (hrr : P1kbRad CT D'.r) (hLT : CT.L = p1NLoc)
  (hN' : P1hkNeck (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) D'.r)
  (hR : P1kdRg CT C₀ D.r) (hR' : P1kdRg CT C₀ D'.r)
  {ι' : Type} {Ob' : ι' → Set (StableMap omS2 3 3 (CT.δ 0))}
  (haut' : ∀ α ∈ ⋃ i, Ob' i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α)
  (hs' : p1hgOb CT hle hE isCutoff_stdCutoff h' ⊆ ⋃ i, Ob' i)

include hEc hT1 hσ hW hr hrc hrr hLT hN' hR hR' in
/-- **A chart on the chain and a chart at a triple point**: the bundles with forms are comparable at
every pair of isomorphic objects, for all twists. -/
theorem p1kd_CT : P1zbLoc (p1hzBd F h haut hs).toB (p1hyBd F' hle hE hT1 h' haut' hs').toB := by
  change P1zbLoc (p1kdB F h) (p1kbT hle hE F' h')
  intro q z hi
  by_cases hq : (ULift.down q).1.1.1 = 0 ∨ (ULift.down q).1.1.2 = 0
  · exact p1kd10_locAt_CT hT1 F F' h h' hEc hσ CT.hδ hW hr.fst hN' hR hR' haut' hs' hLT q z hq hi
  · obtain ⟨h₁, h₂⟩ := not_or.1 hq
    exact p1kb_loc_of_sm CT.h0 CT.hmono (p1kd_sm F h hσ hrc)
      (p1kbT_sm hle hE hEc hT1 F' h' hrr haut' hs')
      (p1hhObj_genus h _) (p1hv9_nodes h _ h₁ h₂) (p1hhObj_class h _) hi

end T

end CN

/-! ## 3. Two charts on the chain -/

section CC

variable {C : NTChart chain3 ntCentre3} {D D' : P1hhDat} (F : P1hzFit C D.r) (F' : P1hzFit C D'.r)
  (h : P1hhOK C D) (h' : P1hhOK C D') (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e) {r : ℝ}
  (hR : P1kdRc C hσ F.h1 r) (hr : D.r ≤ r) (hr' : D'.r ≤ r)
  (hl : D'.lab ≠ Equiv.swap 0 1 * D.lab)
  {ι ι' : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {Ob' : ι' → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {haut' : ∀ α ∈ ⋃ i, Ob' i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hs : p1hhOb C isCutoff_stdCutoff h ⊆ ⋃ i, Ob i)
  (hs' : p1hhOb C isCutoff_stdCutoff h' ⊆ ⋃ i, Ob' i)
  {κ : Type} (A : κ → P1zbB (C.δ 0))

include hR hr hr' hl in
/-- **Two charts on the chain**: the bundles with forms are comparable at every pair of isomorphic
objects, for all twists, when bundle charts which cover the objects with exactly one node are
comparable with both. -/
theorem p1kd_CC
    (hcov : ∀ x : p1hhO C isCutoff_stdCutoff D, P1hvOne x →
      ∃ (k : κ) (p : (A k).O), Nonempty ((p1hhObj h x).Iso ((A k).ob p)))
    (hcmp : ∀ k, P1zbLoc (p1hzBd F h haut hs).toB (A k))
    (hcmp' : ∀ k, P1zbLoc (p1hzBd F' h' haut' hs').toB (A k)) :
    P1zbLoc (p1hzBd F h haut hs).toB (p1hzBd F' h' haut' hs').toB := by
  change ∀ k, P1zbLoc (p1kdB F h) (A k) at hcmp
  change ∀ k, P1zbLoc (p1kdB F' h') (A k) at hcmp'
  change P1zbLoc (p1kdB F h) (p1kdB F' h')
  intro q q' hi
  have one : P1hvOne (ULift.down q) → P1zbLocAt (p1kdB F h) (p1kdB F' h') q q' := fun hq => by
    obtain ⟨f⟩ := hi
    obtain ⟨k, p, ⟨g⟩⟩ := hcov _ hq
    exact (hcmp k q p ⟨g⟩).trans (hcmp' k q' p ⟨f.symm.trans g⟩).symm
  by_cases h₁ : (ULift.down q).1.1.1 = 0 <;> by_cases h₂ : (ULift.down q).1.1.2 = 0
  · exact hR.two D D' F F' h h' hr hr' hl q q' h₁ h₂ hi
  · exact one (Or.inl ⟨h₁, h₂⟩)
  · exact one (Or.inr ⟨h₁, h₂⟩)
  · exact p1kb_loc_of_sm C.h0 C.hmono (p1kd_sm F h hσ (hR.sm.mono hr))
      (p1kd_sm F' h' hσ (hR.sm.mono hr')) (p1hhObj_genus h _) (p1hv9_nodes h _ h₁ h₂)
      (p1hhObj_class h _) hi

end CC

end GWMemoir
