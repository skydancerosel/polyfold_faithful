import GWMemoir.P1Kd9
import GWMemoir.P1Kd5
import GWMemoir.P1Kb8

/-!
# Charts on the chain and charts at triple points: the comparison at one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §2.6 and Theorem 3.13 (p. 72).

* `p1kd10_halfCT`, `p1kd10_halfTC`: the fibre maps between the charts in both directions;
* **`p1kd10_locAt_CT`**, **`p1kd10_locAt_TC`**: the bundles with forms over a twisted chart on the
  chain and over a chart at a twisted triple point are locally comparable at the pairs of isomorphic
  objects with one node: the pull-back of the `(0,1)`-forms along the unique isomorphisms is a local
  strong bundle isomorphism over the local sc-diffeomorphism of the bases.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Pair

variable {CT : NTChart sphTree2 ntCentre2} {C₀ : NTChart chain3 ntCentre3} {hle : P1NBLe CT}
  {hE : P1TripObjE0 CT} (hT1 : ∀ j, (ntA2 CT).s0 j = 1)

set_option hygiene false in
local notation "CC" => p1gCC C₀ CT

variable {D : P1hhDat} {D' : P1hgDat} (F : P1hzFit CC D.r) (F' : P1hyFit CT D')
  (h : P1hhOK CC D)
  (h' : P1hgOK (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) D')
  (hEc : P1TripEc CT) (hσ : ∃ e : (CC).s = 2, (CC).σ = ntSig3 ∘ Fin.cast e)
  (hδ : ∀ m, CT.δ m < 2 * Real.pi) {κw Dw : ℝ} (hW : P1ndtWt CT.δ κw Dw)
  (hN : P1hwNkC CC D.r)
  (hN' : P1hkNeck (p1nb_isStdNeck CT) CT.δ CT.h0 CT.hmono (p1nb_dense CT) D'.r)
  (hR : P1kdRg CT C₀ D.r) (hR' : P1kdRg CT C₀ D'.r)

set_option hygiene false in
local notation "DC" => parDom (ℂ × ℂ) (ntEuSc CC)
set_option hygiene false in
local notation "ET" => parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc CT)
set_option hygiene false in
local notation "OC" => p1hhO CC isCutoff_stdCutoff D
set_option hygiene false in
local notation "OT" => p1hgO CT isCutoff_stdCutoff D'
set_option hygiene false in
local notation "ΦC" => p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam CC)

include hT1 hEc hσ hδ hW hN hN' hR hR' in
/-- **The fibre maps from a chart on the chain to a chart at a triple point** near an object with
one node are the pull-back of the `(0,1)`-forms. -/
theorem p1kd10_halfCT (x : ULift.{1} OC) (x' : ULift.{1} OT) (h₁ : x.down.1.1.1 = 0)
    (h₂ : x.down.1.1.2 ≠ 0) (hx' : x'.down.1.1.2 = 0)
    (hi : Nonempty ((p1hhObj h x.down).Iso (p1hyOb hle hE h' x'.down))) :
    P1kaHalf (W := ntEuSc CC) (Φ := ΦC) (fun y : ULift.{1} OC => p1hhObj h y.down)
      (fun y v ζ => (p1hzAt F h y.down).Rep v ζ)
      (W' := ntEuSc CT) (Φ' := p1bcTFam CT)
      (fun y : ULift.{1} OT => p1hyOb hle hE h' y.down)
      (fun y v ζ => (p1hyAt F' hle hE h' y.down).Rep v ζ) x := by
  obtain ⟨G₀, b, T, g1, g2, g3, g4, g5, g6⟩ := p1kd9_formsCT hT1 F'.hs0 F.h1 F.hL h h' hEc hσ hδ hW
    hN hN' hR hR' x.down x'.down h₁ h₂ hi
  set G : Set ((DC) 0) := G₀ ∩ b ⁻¹' {z | ‖z‖ < (p1bcTFam CT).r} with hGdef
  have hGo : IsOpen G := g3.isSc1.isSc0.continuousOn_base.isOpen_inter_preimage g1
    (isOpen_lt continuous_norm continuous_const)
  have hxG : x.down.1 ∈ G := ⟨g2, by
    change ‖b x.down.1‖ < (p1bcTFam CT).r
    rw [g4]; exact p1kb7_lt F' hle hE x'.down hx'⟩
  have hGd := p1nsi_isScDomain (Y := DC) hGo
  have hP := p1by_fib_P (V' := ℂ × ℂ) (W := ntEuSc CC) (p1bcTFam CT) hGo
    (g3.of_subset hGd inter_subset_left) fun q hq => hq.2
  have hT := g5.mono hGo (G' := G) inter_subset_left
  refine ⟨G, fun q => ((p1bcTFam CT).P (b q) 0 : (ntFib CT) 0 →L[ℝ] (ntFib CT) 0).comp (T q), hGo,
    hxG, P1BvFib.comp hGo hP hT, fun y y' hy hyy => ?_⟩
  obtain ⟨k1, k2⟩ := g6 y.down y'.down hy.1 hyy
  refine ⟨fun ζ _ => ?_, fun t ht f v ζ hv => ?_⟩
  · change (p1bcTFam CT).P y'.down.1.1 0 ((p1bcTFam CT).P (b y.down.1) 0 (T y.down.1 ζ)) =
      (p1bcTFam CT).P (b y.down.1) 0 (T y.down.1 ζ)
    rw [← k1]
    exact p1kb7_P_idem (D := D') y'.down _
  · obtain ⟨m1, m2⟩ := p1kd4_out F h y.down v ζ hv
    refine p1kb5_in F' hle hE h' y'.down (T y.down.1 v.1.down) (t v) _ ?_ ⟨fun z => ?_, ?_⟩
    · refine (ht v).trans ?_
      change (p1bcTFam CT).P (b y.down.1) 0 (T y.down.1 v.1.down) = _
      rw [← k1, p1hy_P (p1hy_mem_O y'.down.2).1.le]
      exact congrArg (fun a => p1b3Rho CT a 0 (T y.down.1 v.1.down)) (p1kb7_const _).symm
    · have k := NodalSurface.Iso.pullbackForm_mem jStd f.symm.φ (x := z) (m1 _)
      have e : (p1hhObj h y.down).u (f.symm.φ.φ z) = (p1hyOb hle hE h' y'.down).u z :=
        f.symm.comm z
      rw [e] at k
      exact k
    · exact k2 f _ ζ m2

include hT1 hEc hσ hδ hW hN hN' hR hR' in
/-- **The fibre maps from a chart at a triple point to a chart on the chain** near an object with
one node are the pull-back of the `(0,1)`-forms. -/
theorem p1kd10_halfTC (hLT : CT.L = p1NLoc) (x' : ULift.{1} OT) (x : ULift.{1} OC)
    (h₁ : x.down.1.1.1 = 0) (h₂ : x.down.1.1.2 ≠ 0) (hx' : (p1ttJ CT hle x'.down.1).1 = 0)
    (hi : Nonempty ((p1hyOb hle hE h' x'.down).Iso (p1hhObj h x.down))) :
    P1kaHalf (W := ntEuSc CT) (Φ := p1bcTFam CT)
      (fun y : ULift.{1} OT => p1hyOb hle hE h' y.down)
      (fun y v ζ => (p1hyAt F' hle hE h' y.down).Rep v ζ)
      (W' := ntEuSc CC) (Φ' := ΦC) (fun y : ULift.{1} OC => p1hhObj h y.down)
      (fun y v ζ => (p1hzAt F h y.down).Rep v ζ) x' := by
  obtain ⟨G₀, b, T, g1, g2, g3, g4, g5, g6⟩ := p1kd9_formsTC hT1 F'.hs0 F.h1 F.hL h h' hEc hσ hδ hW
    hN hN' hR hR' hLT x'.down x.down h₁ h₂ hx' hi
  set Φ := ΦC with hΦ
  set G : Set ((ET) 0) := G₀ ∩ b ⁻¹' {z | ‖z‖ < Φ.r} with hGdef
  have hGo : IsOpen G := g3.isSc1.isSc0.continuousOn_base.isOpen_inter_preimage g1
    (isOpen_lt continuous_norm continuous_const)
  have hxG : x'.down.1 ∈ G := ⟨g2, by
    change ‖b x'.down.1‖ < ntA0 CC
    rw [g4]
    exact ((p1cuO_mem_iff CC isCutoff_stdCutoff).1 x.down.2.1).1.trans_le
      (p1gb9_ntSpA1_le_ntA0 CC)⟩
  have hGd := p1nsi_isScDomain (Y := ET) hGo
  have hP := p1by_fib_P (V' := ℂ × (Fin sphTree2.k → ℂ)) (W := ntEuSc CT) Φ hGo
    (g3.of_subset hGd inter_subset_left) fun q hq => hq.2
  have hT := g5.mono hGo (G' := G) inter_subset_left
  refine ⟨G, fun q => (Φ.P (b q) 0 : Φ.X 0 →L[ℝ] Φ.X 0).comp (T q), hGo, hxG,
    P1BvFib.comp hGo hP hT, fun y y' hy hyy => ?_⟩
  obtain ⟨k1, k2⟩ := g6 y.down y'.down hy.1 hyy
  refine ⟨fun ζ _ => ?_, fun t ht f v ζ hv => ?_⟩
  · change Φ.P y'.down.1.1 0 (Φ.P (b y.down.1) 0 (T y.down.1 ζ)) = Φ.P (b y.down.1) 0 (T y.down.1 ζ)
    rw [k1]
    exact Φ.idem _ hy.2 (T y.down.1 ζ)
  · obtain ⟨m1, m2⟩ := p1kb5_out F' hle hE h' y.down v ζ hv
    refine p1kd4_in F h y'.down (T y.down.1 v.1.down) (t v) _ ?_ (fun z => ?_) ?_
    · refine (ht v).trans ?_
      change Φ.P (b y.down.1) 0 _ = _
      rw [← k1]; rfl
    · have hh := NodalSurface.Iso.pullbackForm_mem jStd f.symm.φ (x := z) (m1 _)
      have e : (p1hyOb hle hE h' y.down).u (f.symm.φ.φ z) = (p1hhObj h y'.down).u z :=
        f.symm.comm z
      rw [e] at hh
      exact hh
    · exact k2 f _ ζ m1 m2

variable {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (CT.δ 0))}
  (haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α)
  (hs : p1hgOb CT hle hE isCutoff_stdCutoff h' ⊆ ⋃ i, Ob i)

include hT1 hEc hσ hδ hW hN hN' hR hR' haut hs in
/-- **The bundles with forms over a chart on the chain and over a chart at a triple point are
locally comparable** at every pair of isomorphic objects with a node. -/
theorem p1kd10_locAt_CT (hLT : CT.L = p1NLoc) (q : ULift.{1} OC) (z : ULift.{1} OT)
    (hq : q.down.1.1.1 = 0 ∨ q.down.1.1.2 = 0)
    (hi : Nonempty ((p1hhObj h q.down).Iso (p1hyOb hle hE h' z.down))) :
    P1zbLocAt (p1kdB F h) (p1kbT hle hE F' h') q z := by
  obtain ⟨f⟩ := id hi
  rcases p1hw_type_T h h' q.down z.down f with ⟨h₁, h₂, hz⟩ | ⟨h₁, h₂, -⟩
  swap
  · exact absurd hq (not_or.2 ⟨h₁, h₂⟩)
  have hz2 : z.down.1.1.2 = 0 := funext fun j => by rw [p1nb_fin_eq j]; exact hz
  exact p1ka_locAt_of_halves (V := ℂ × ℂ) (V' := ℂ × (Fin sphTree2.k → ℂ)) (p1kd_good F h)
    (p1kbT_good hle hE hT1 F' h' haut hs)
    (p1hw_locAt_CT (hT1 := hT1) (hs1 := F.h1) (hL := F.hL) h h' hEc hσ hδ hW hN hN' q z hq hi)
    (p1kd10_halfCT hT1 F F' h h' hEc hσ hδ hW hN hN' hR hR' q z h₁ h₂ hz2 hi)
    (p1kd10_halfTC hT1 F F' h h' hEc hσ hδ hW hN hN' hR hR' hLT z q h₁ h₂ hz
      (hi.map fun f => f.symm))

include hT1 hEc hσ hδ hW hN hN' hR hR' haut hs in
/-- **The bundles with forms over a chart at a triple point and over a chart on the chain are
locally comparable** at every pair of isomorphic objects with a node. -/
theorem p1kd10_locAt_TC (hLT : CT.L = p1NLoc) (z : ULift.{1} OT) (q : ULift.{1} OC)
    (hz : z.down.1.1.2 p1nbJ = 0)
    (hi : Nonempty ((p1hyOb hle hE h' z.down).Iso (p1hhObj h q.down))) :
    P1zbLocAt (p1kbT hle hE F' h') (p1kdB F h) z q := by
  obtain ⟨f⟩ := id hi
  rcases p1hw_type_T h h' q.down z.down f.symm with ⟨h₁, h₂, -⟩ | ⟨-, -, h3⟩
  swap
  · exact absurd hz h3
  have hz2 : z.down.1.1.2 = 0 := funext fun j => by rw [p1nb_fin_eq j]; exact hz
  exact p1ka_locAt_of_halves (V := ℂ × (Fin sphTree2.k → ℂ)) (V' := ℂ × ℂ)
    (p1kbT_good hle hE hT1 F' h' haut hs) (p1kd_good F h)
    (p1hw_locAt_TC (hT1 := hT1) (hs1 := F.h1) (hL := F.hL) h h' hEc hσ hδ hW hN hN' q z hz2 hi)
    (p1kd10_halfTC hT1 F F' h h' hEc hσ hδ hW hN hN' hR hR' hLT z q h₁ h₂ hz hi)
    (p1kd10_halfCT hT1 F F' h h' hEc hσ hδ hW hN hN' hR hR' q z h₁ h₂ hz2
      (hi.map fun f => f.symm))

end Pair

end GWMemoir
