import GWMemoir.P1Kd15
import GWMemoir.P1Ka7

/-!
# The bundles with forms over a chart on the chain and over a chart at a nodal centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), Theorem 2.55 (pp. 57–60) and §2.6, for the bundles of `(0,1)`-forms.

* **`p1kd16_halfCN`**, **`p1kd16_halfNC`**: near an object with one node the pull-back of the
  `(0,1)`-forms along the unique isomorphisms is represented by fibre maps, in both directions;
* **`p1kd16_locAt_CN`**, **`p1kd16_locAt_NC`**: the bundles with forms over a chart on the chain
  and over a chart at a nodal centre are locally comparable at every pair of isomorphic objects
  with a node.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

section Pair

variable {CT : NTChart sphTree2 ntCentre2} {C₀ : NTChart chain3 ntCentre3} (hle : P1NBLe CT)
  (hE : P1TripObjE0 CT) (hEc : P1TripEc CT) (hT1 : ∀ j, (ntA2 CT).s0 j = 1)

set_option hygiene false in
local notation "CC" => p1gCC C₀ CT

variable {D : P1hhDat} (F : P1hzFit CC D.r) (h : P1hhOK CC D)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hB : IsStdNeck B}
  {hDB : P1NDense hB CT.δ CT.h0 CT.hmono} {hGC : GlueCharts B} {hσD : P1NSigDisc B}
  {D' : P1hfDat} (F' : P1htFit (A := B) CT.δ D'.r) (h' : P1hfOK hB CT.δ CT.h0 CT.hmono hDB D')
  (hσ : ∃ e : (CC).s = 2, (CC).σ = ntSig3 ∘ Fin.cast e) (hsB : ∀ j, B.s0 j = 1)
  (hδ : ∀ m, CT.δ m < 2 * Real.pi) {κw Dw : ℝ} (hW : P1ndtWt CT.δ κw Dw)
  (hN : P1hwNkB CC F.h1 D.r) (hN' : P1hkNeck hB CT.δ CT.h0 CT.hmono hDB D'.r)
  (hR : P1kdRn CC F.h1 hB hDB D.r) (hR' : P1kdRn CC F.h1 hB hDB D'.r)

set_option hygiene false in
local notation "DC" => parDom (ℂ × ℂ) (ntEuSc CC)
set_option hygiene false in
local notation "EN" => parDom ℂ (p1NEuSc hB CT.δ CT.h0 CT.hmono hDB)
set_option hygiene false in
local notation "OC" => p1hhO CC isCutoff_stdCutoff D
set_option hygiene false in
local notation "ON" => p1hfO hB CT.δ CT.h0 CT.hmono hDB hGC hσD CT.hδ0 isCutoff_stdCutoff D'
set_option hygiene false in
local notation "ΦC" => p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam CC)
set_option hygiene false in
local notation "ΦN" => p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam F'.C)

include hle hE hEc hT1 hσ hsB hδ hW hN hN' hR hR' in
/-- **The fibre maps from a chart on the chain to a chart at a nodal centre** near an object with
one node are the pull-back of the `(0,1)`-forms. -/
theorem p1kd16_halfCN (x : ULift.{1} OC) (x' : ULift.{1} ON) (h₂ : x.down.1.1.2 = 0)
    (hi : Nonempty ((p1hhObj h x.down).Iso (p1hfObj h' x'.down))) :
    P1kaHalf (W := ntEuSc CC) (Φ := ΦC) (fun y : ULift.{1} OC => p1hhObj h y.down)
      (fun y v ζ => (p1hzAt F h y.down).Rep v ζ)
      (W' := p1NEuSc hB CT.δ CT.h0 CT.hmono hDB) (Φ' := ΦN)
      (fun y : ULift.{1} ON => p1hfObj h' y.down)
      (fun y v ζ => (p1htAt F' h' y.down).Rep v ζ) x := by
  obtain ⟨G₀, b, T, g1, g2, g3, g4, g5, g6⟩ := p1kd15_formsCN hle hE hEc hT1 F.h1 F.hL h hGC hσD h'
    hσ hsB hδ hW hN hN' hR hR' F'.C F'.hs0 F'.hδe x.down x'.down h₂ hi
  set Φ := ΦN with hΦ
  set G : Set ((DC) 0) := G₀ ∩ b ⁻¹' {z | ‖z‖ < Φ.r} with hGdef
  have hGo : IsOpen G := g3.isSc1.isSc0.continuousOn_base.isOpen_inter_preimage g1
    (isOpen_lt continuous_norm continuous_const)
  have hxG : x.down.1 ∈ G := ⟨g2, by
    change ‖b x.down.1‖ < Φ.r
    rw [g4, norm_zero]; exact Φ.r_pos⟩
  have hGd := p1nsi_isScDomain (Y := DC) hGo
  have hP := p1by_fib_P (V' := ℂ × ℂ) (W := ntEuSc CC) Φ hGo
    (g3.of_subset hGd inter_subset_left) fun q hq => hq.2
  have hT := g5.mono hGo (G' := G) inter_subset_left
  refine ⟨G, fun q => (Φ.P (b q) 0 : Φ.X 0 →L[ℝ] Φ.X 0).comp (T q), hGo, hxG,
    P1BvFib.comp hGo hP hT, fun y y' hy hyy => ?_⟩
  obtain ⟨k1, k2⟩ := g6 y.down y'.down hy.1 hyy
  refine ⟨fun ζ _ => ?_, fun t ht f v ζ hv => ?_⟩
  · change Φ.P y'.down.1.1 0 (Φ.P (b y.down.1) 0 (T y.down.1 ζ)) = Φ.P (b y.down.1) 0 (T y.down.1 ζ)
    rw [k1]
    exact Φ.idem _ hy.2 (T y.down.1 ζ)
  · obtain ⟨m1, m2⟩ := p1kd4_out F h y.down v ζ hv
    refine p1ka3_in F' h' y'.down (T y.down.1 v.1.down) (t v) _ ?_ ⟨fun z => ?_, ?_⟩
    · refine (ht v).trans ?_
      change Φ.P (b y.down.1) 0 _ = _
      rw [← k1]; rfl
    · have hh := NodalSurface.Iso.pullbackForm_mem jStd f.symm.φ (x := z) (m1 _)
      have e : (p1hhObj h y.down).u (f.symm.φ.φ z) = (p1hfObj h' y'.down).u z := f.symm.comm z
      rw [e] at hh
      exact hh
    · exact k2 f _ ζ m2

include hle hE hEc hT1 hσ hsB hδ hW hN hN' hR hR' in
/-- **The fibre maps from a chart at a nodal centre to a chart on the chain** near an object with
one node are the pull-back of the `(0,1)`-forms. -/
theorem p1kd16_halfNC (x' : ULift.{1} ON) (x : ULift.{1} OC) (hz : x'.down.1.1 = 0)
    (hi : Nonempty ((p1hfObj h' x'.down).Iso (p1hhObj h x.down))) :
    P1kaHalf (W := p1NEuSc hB CT.δ CT.h0 CT.hmono hDB) (Φ := ΦN)
      (fun y : ULift.{1} ON => p1hfObj h' y.down)
      (fun y v ζ => (p1htAt F' h' y.down).Rep v ζ)
      (W' := ntEuSc CC) (Φ' := ΦC) (fun y : ULift.{1} OC => p1hhObj h y.down)
      (fun y v ζ => (p1hzAt F h y.down).Rep v ζ) x' := by
  obtain ⟨G₀, b, T, g1, g2, g3, g4, g5, g6⟩ := p1kd15_formsNC hle hE hEc hT1 F.h1 F.hL h hGC hσD h'
    hσ hsB hδ hW hN hN' hR hR' F'.C F'.hs0 F'.hδe x'.down x.down hz hi
  set Φ := ΦC with hΦ
  set G : Set ((EN) 0) := G₀ ∩ b ⁻¹' {z | ‖z‖ < Φ.r} with hGdef
  have hGo : IsOpen G := g3.isSc1.isSc0.continuousOn_base.isOpen_inter_preimage g1
    (isOpen_lt continuous_norm continuous_const)
  have hxG : x'.down.1 ∈ G := ⟨g2, by
    change ‖b x'.down.1‖ < ntA0 CC
    rw [g4]
    exact ((p1cuO_mem_iff CC isCutoff_stdCutoff).1 x.down.2.1).1.trans_le
      (p1gb9_ntSpA1_le_ntA0 CC)⟩
  have hGd := p1nsi_isScDomain (Y := EN) hGo
  have hP := p1by_fib_P (V' := ℂ) (W := p1NEuSc hB CT.δ CT.h0 CT.hmono hDB) Φ hGo
    (g3.of_subset hGd inter_subset_left) fun q hq => hq.2
  have hT := g5.mono hGo (G' := G) inter_subset_left
  refine ⟨G, fun q => (Φ.P (b q) 0 : Φ.X 0 →L[ℝ] Φ.X 0).comp (T q), hGo, hxG,
    P1BvFib.comp hGo hP hT, fun y y' hy hyy => ?_⟩
  obtain ⟨k1, k2⟩ := g6 y.down y'.down hy.1 hyy
  refine ⟨fun ζ _ => ?_, fun t ht f v ζ hv => ?_⟩
  · change Φ.P y'.down.1.1 0 (Φ.P (b y.down.1) 0 (T y.down.1 ζ)) = Φ.P (b y.down.1) 0 (T y.down.1 ζ)
    rw [k1]
    exact Φ.idem _ hy.2 (T y.down.1 ζ)
  · obtain ⟨m1, m2⟩ := p1ka3_out F' h' y.down v ζ hv
    refine p1kd4_in F h y'.down (T y.down.1 v.1.down) (t v) _ ?_ (fun z => ?_) ?_
    · refine (ht v).trans ?_
      change Φ.P (b y.down.1) 0 _ = _
      rw [← k1]; rfl
    · have hh := NodalSurface.Iso.pullbackForm_mem jStd f.symm.φ (x := z) (m1 _)
      have e : (p1hfObj h' y.down).u (f.symm.φ.φ z) = (p1hhObj h y'.down).u z := f.symm.comm z
      rw [e] at hh
      exact hh
    · exact k2 f _ ζ m2

include hle hE hEc hT1 hσ hsB hδ hW hN hN' hR hR' in
/-- **The bundles with forms over a chart on the chain and over a chart at a nodal centre are
locally comparable** at every pair of isomorphic objects with a node. -/
theorem p1kd16_locAt_CN (q : ULift.{1} OC) (z : ULift.{1} ON)
    (hq : q.down.1.1.1 = 0 ∨ q.down.1.1.2 = 0)
    (hi : Nonempty ((p1hhObj h q.down).Iso (p1hfObj h' z.down))) :
    P1zbLocAt (p1kdB F h) (p1ka7B hGC hσD CT.hδ0 F' h') q z := by
  obtain ⟨f⟩ := id hi
  obtain ⟨h₁, h2⟩ := p1hw_type_N (hL := F.hL) h h' q.down z.down f
  have h₂ := hq.resolve_left h₁
  exact p1ka_locAt_of_halves (V := ℂ × ℂ) (V' := ℂ) (p1kd_good F h)
    (p1ka7_good (hG := hGC) (hσ := hσD) (hδ0 := CT.hδ0) F' hsB h')
    (p1hw_locAt_CN (hs1 := F.h1) (hL := F.hL) h h' hσ hsB hδ hW hN hN' q z hq hi)
    (p1kd16_halfCN hle hE hEc hT1 F h F' h' hσ hsB hδ hW hN hN' hR hR' q z h₂ hi)
    (p1kd16_halfNC hle hE hEc hT1 F h F' h' hσ hsB hδ hW hN hN' hR hR' z q (h2.1 h₂)
      (hi.map fun f => f.symm))

include hle hE hEc hT1 hσ hsB hδ hW hN hN' hR hR' in
/-- **The bundles with forms over a chart at a nodal centre and over a chart on the chain are
locally comparable** at every pair of isomorphic objects with a node. -/
theorem p1kd16_locAt_NC (z : ULift.{1} ON) (q : ULift.{1} OC) (hz : z.down.1.1 = 0)
    (hi : Nonempty ((p1hfObj h' z.down).Iso (p1hhObj h q.down))) :
    P1zbLocAt (p1ka7B hGC hσD CT.hδ0 F' h') (p1kdB F h) z q := by
  obtain ⟨f⟩ := id hi
  have h₂ := (p1hw_type_N (hL := F.hL) h h' q.down z.down f.symm).2.2 hz
  exact p1ka_locAt_of_halves (V := ℂ) (V' := ℂ × ℂ) (p1ka7_good (hG := hGC) (hσ := hσD) (hδ0 := CT.hδ0) F' hsB h')
    (p1kd_good F h)
    (p1hw_locAt_NC (hs1 := F.h1) (hL := F.hL) h h' hσ hsB hδ hW hN hN' q z hz hi)
    (p1kd16_halfNC hle hE hEc hT1 F h F' h' hσ hsB hδ hW hN hN' hR hR' z q hz hi)
    (p1kd16_halfCN hle hE hEc hT1 F h F' h' hσ hsB hδ hW hN hN' hR hR' q z h₂
      (hi.map fun f => f.symm))

end Pair

end GWMemoir
