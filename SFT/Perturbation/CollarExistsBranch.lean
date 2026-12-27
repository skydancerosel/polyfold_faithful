import SFT.Perturbation.CollarExistsInput
import SFT.Perturbation.CollarExistsSection
import SFT.Perturbation.InductionSolutionsVanish

/-!
# The branches of the collar formula as sc⁺-sections

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.4.

* `isScPlusSectionOn_push`: local isomorphisms of strong bundles carry sc⁺-sections to sc⁺-sections.
* `ChartTriv.vec`: the vector of the model `K → O` over a chart which belongs to a vector of the bundle; `ChartTriv.up_form`: its form.
* `ChartTriv.ofVec ξ`: the section which is given by a function `ξ` on the parameters of the chart.
* **`isScPlusSectionOn_branch`**: for maps `κ_b` from the chart at `p` to charts at the pieces, with operators `A_b(x)` over `κ_b`, and sc⁺-sections `s_b` over the charts at the pieces, the section `x ↦ ∑_b A_b(x) s_b(κ_b(x))` is an sc⁺-section.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

/-! ## 1. Local isomorphisms -/

namespace Polyfold.StrongBundle

variable {X X' : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] [TopologicalSpace X'] [T2Space X'] [ParacompactSpace X'] {PX : MPolyfold X} {PX' : MPolyfold X'}
  {Y Y' : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] [TopologicalSpace Y'] [T2Space Y'] [ParacompactSpace Y'] {P : Y → X} {P' : Y' → X'}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] [∀ x, AddCommGroup (P' ⁻¹' {x})] [∀ x, Module ℝ (P' ⁻¹' {x})] {B : StrongBundle PX P} {B' : StrongBundle PX' P'}

/-- **A local isomorphism carries sc⁺-sections to sc⁺-sections.** -/
theorem IsLocalIso₂.isScPlusSectionOn_push {f : X → X'} {g : X' → X} {Φ : Y → Y'} {Ψ : Y' → Y} {U : Set X} {U' : Set X'} (h : B.IsLocalIso₂ B' f g Φ Ψ U U') {s : X → Y} {W : Set X} (hs : B.IsScPlusSectionOn s W) (hW : W ⊆ U) :
    B'.IsScPlusSectionOn (fun x' => Φ (s (g x'))) (U' ∩ g ⁻¹' W) := by
  obtain ⟨h1, G, h2, h3⟩ := hs
  obtain ⟨Φ₁, Ψ₁, a1, -, a3⟩ := h.one
  have hm : ∀ x' ∈ U' ∩ g ⁻¹' W, G (g x') ∈ (P ∘ B.oneVal) ⁻¹' U := fun x' hx => by
    rw [mem_preimage, Function.comp_apply, h2 _ hx.2, h1 _ hx.2]; exact hW hx.2
  have ho : IsOpen (U' ∩ g ⁻¹' W) := h.base.isScSmoothOn_inv.continuousOn.isOpen_inter_preimage h.base.isScSmoothOn_inv.isOpen h3.isOpen
  refine ⟨fun x' hx => ?_, fun x' => Φ₁ (G (g x')), fun x' hx => ?_, ?_⟩
  · rw [h.covers (by rw [h1 _ hx.2]; exact hW hx.2), h1 _ hx.2, h.base.right_inv _ hx.1]
  · rw [a1 _ (hm x' hx), h2 _ hx.2]
  · have b1 : PX'.IsScSmoothOn B.toMPolyfold1 (fun x' => G (g x')) (U' ∩ g ⁻¹' W) := MPolyfold.IsScSmoothOn.comp h3 (h.base.isScSmoothOn_inv.mono ho inter_subset_left) fun _ hx => hx.2
    exact MPolyfold.IsScSmoothOn.comp a3.isScSmoothOn b1 hm

theorem IsScPlusSectionOn.congr' {s s' : X → Y} {W : Set X} (h : B.IsScPlusSectionOn s W) (e : EqOn s' s W) : B.IsScPlusSectionOn s' W := by
  obtain ⟨h1, G, h2, h3⟩ := h
  exact ⟨fun y hy => by rw [e hy]; exact h1 y hy, G, fun y hy => (h2 y hy).trans (e hy).symm, h3⟩

end Polyfold.StrongBundle

namespace SFT

open BuildingDisks NodedSurface ChartData SFT.Perturbation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] [CompactSpace Q] [HasProperEmbedding E Q] {δ : WeightSequence J}

/-! ## 2. Vectors and forms -/

namespace ChartData.FormData

variable {X : ChartData δ} (D : X.FormData)

theorem fibMap_of_mem {p : X.O} {ξ : X.Fm 0} (h : ξ ∈ D.model.fib p) : D.model.fibMap p ξ = ξ := D.model.mem_fib.1 h

theorem up_offForm {p : X.O} {ξ : X.Fm 0} (h : ξ ∈ D.model.fib p) : Building.Forms.up _ (D.offForm ξ p) = D.formOf p ξ h :=
  congrArg (Building.Forms.up _) (congrArg (D.fibreEquiv₀ p (m := 0) (Nat.zero_le 1)) (Subtype.ext (D.fibMap_of_mem h)))

theorem formOf_inj {p : X.O} {ξ ξ' : X.Fm 0} {h : ξ ∈ D.model.fib p} {h' : ξ' ∈ D.model.fib p} (e : D.formOf p ξ h = D.formOf p ξ' h') : ξ = ξ' :=
  congrArg Subtype.val ((D.fibreEquiv₀ p (m := 0) (Nat.zero_le 1)).injective ((Building.Forms.up _).injective e))

theorem formOf_sum {ι : Type} (s : Finset ι) {p : X.O} {ξ : ι → X.Fm 0} (h : ∀ i, ξ i ∈ D.model.fib p) : D.formOf p (∑ i ∈ s, ξ i) (Submodule.sum_mem _ fun i _ => h i) = ∑ i ∈ s, D.formOf p (ξ i) (h i) := by
  rw [← D.up_offForm]
  change Building.Forms.up _ (D.offFormL p _) = _
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => D.up_offForm (h i)

end ChartData.FormData

namespace ChartTriv

variable {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x)

/-- The vector of the model which belongs to `w`. -/
def vec (w : R.S.A.W) : T.i.X.Fm 0 := (T.Φ w).down.1.2

theorem proj_Φ' {y : R.S.A.Obj} (hy : y ∈ T.V) {w : R.S.A.W} (hw : R.S.A.P w = y) : T.i.D.proj (T.Φ w) = T.ψ y := (T.iso.covers (by rw [hw]; exact hy)).trans (congrArg T.ψ hw)

theorem vec_mem {y : R.S.A.Obj} (hy : y ∈ T.V) {w : R.S.A.W} (hw : R.S.A.P w = y) : T.vec w ∈ T.i.D.model.fib (T.pt y) := by
  have h : ∀ k : T.i.D.Total, k.down.1.2 ∈ T.i.D.model.fib (T.i.D.proj k).down := fun k => (T.i.D.model.mem_K_iff_fib k.down.2.1).1 k.down.2
  have h1 := h (T.Φ w)
  rwa [T.proj_Φ' hy hw] at h1

theorem up_form {y : R.S.A.Obj} (hy : y ∈ T.V) (w : R.S.A.P ⁻¹' {y}) : Building.Forms.up _ (T.form y w) = T.i.D.formOf (T.pt y) (T.vec w) (T.vec_mem hy w.2) := by
  rw [T.form_apply hy w (T.proj_Φ' hy w.2)]; rfl

open Classical in
/-- **The section given by a function `ξ`** on the parameters of the chart, zero off the domain of the trivialization. -/
def ofVec (ξ : T.i.X.Sp 0 → T.i.X.Fm 0) (y : R.S.A.Obj) : R.S.A.W := if y ∈ T.V then T.Φinv (T.i.D.model.retSec (ξ (T.pt y).1) (T.ψ y)) else fiberZero R.S.A.P y

theorem ofVec_eq_offSec (ξ : T.i.X.Sp 0 → T.i.X.Fm 0) (y : R.S.A.Obj) : T.ofVec ξ y = T.offSec (ξ (T.pt y).1) y := rfl

theorem isSection_ofVec (ξ : T.i.X.Sp 0 → T.i.X.Fm 0) : IsSection R.S.A.P (T.ofVec ξ) := fun y => T.isSection_offSec _ y

theorem up_form_ofVec (ξ : T.i.X.Sp 0 → T.i.X.Fm 0) {y : R.S.A.Obj} (hy : y ∈ T.V) (h : ξ (T.pt y).1 ∈ T.i.D.model.fib (T.pt y)) (w : R.S.A.P ⁻¹' {y}) (hw : w.1 = T.ofVec ξ y) :
    Building.Forms.up _ (T.form y w) = T.i.D.formOf (T.pt y) (ξ (T.pt y).1) h := by
  rw [T.form_offSec _ hy w hw]; exact T.i.D.up_offForm h

theorem isScPlusSectionOn_ofVec {ξ : T.i.X.Sp 0 → T.i.X.Fm 0} {U' : Set T.i.X.Space} (hU : U' ⊆ T.V') (h : T.i.D.bundle.IsScPlusSectionOn (fun x => T.i.D.model.retSec (ξ x.down.1) x) U') : IsScPlusSectionOn R.S.A (T.ofVec ξ) (T.V ∩ T.ψ ⁻¹' U') :=
  (T.iso.symm.isScPlusSectionOn_push h hU).congr' fun _ hy => if_pos hy.1

end ChartTriv

/-! ## 3. The branches -/

open Classical in
/-- The object over the point `q` of the chart (over the centre, if `q` is no point of `O`). -/
def ChartTriv.objAt {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x) (q : T.i.X.Sp 0) : R.S.A.Obj := T.ψinv (if h : q ∈ T.i.X.O then ULift.up ⟨q, h⟩ else T.i.X.centerPt)

theorem ChartTriv.objAt_of_mem {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x) {q : T.i.X.Sp 0} (h : q ∈ T.i.X.O) : T.objAt q = T.ψinv (ULift.up ⟨q, h⟩) := by rw [objAt, dif_pos h]

/-- **The branches are sc⁺-sections.** -/
theorem isScPlusSectionOn_branch {R : CRRep δ} {x : R.S.A.Obj} (T : ChartTriv R x) {K : Type} [Fintype K] {xb : K → R.S.A.Obj} (Tb : ∀ b, ChartTriv R (xb b)) {Ob : K → Set R.S.A.Obj} (hOb : ∀ b, Ob b ⊆ (Tb b).V) {s : K → R.S.A.Obj → R.S.A.W} (hs : ∀ b, IsScPlusSectionOn R.S.A (s b) (Ob b))
    {N : Set (T.i.X.Sp 0)} (hN : IsOpen N) {κ : ∀ b, T.i.X.Sp 0 → (Tb b).i.X.Sp 0} (hκ : ∀ b, IsScSmooth (E := T.i.X.Sp) (F := (Tb b).i.X.Sp) (N ∩ {x | ∀ m, 0 ≤ x.1.1 m}) (κ b)) {A : ∀ b, T.i.X.Sp 0 → (Tb b).i.X.Fm 0 →L[ℝ] T.i.X.Fm 0}
    (hA : ∀ b, ScFibMap (E := T.i.X.Sp) (F := (Tb b).i.X.Fm) (F' := T.i.X.Fm) (N ∩ {x | ∀ m, 0 ≤ x.1.1 m}) (A b)) (hq : ∀ b, ∀ x ∈ N, x ∈ T.i.X.O → ∃ h : κ b x ∈ (Tb b).i.X.O, ULift.up ⟨κ b x, h⟩ ∈ (Tb b).V' ∧ (Tb b).objAt (κ b x) ∈ Ob b)
    (hF : ∀ b, ∀ x ∈ N, ∀ hx : x ∈ T.i.X.O, ∀ (h : κ b x ∈ (Tb b).i.X.O), ∀ ξ ∈ (Tb b).i.D.model.fib ⟨κ b x, h⟩, A b x ξ ∈ T.i.D.model.fib ⟨x, hx⟩) :
    IsScPlusSectionOn R.S.A (T.ofVec fun x => ∑ b, A b x ((Tb b).vec (s b ((Tb b).objAt (κ b x))))) (T.V ∩ {y | (T.pt y).1 ∈ N}) := by
  have hNo : IsOpen {x : T.i.X.Space | x.down.1 ∈ N} := hN.preimage (continuous_subtype_val.comp continuous_uliftDown)
  have hU : IsOpen (T.V' ∩ {x : T.i.X.Space | x.down.1 ∈ N}) := T.iso.base.isOpen_target.inter hNo
  have key : T.i.D.bundle.IsScPlusSectionOn (fun x => T.i.D.model.retSec (∑ b, A b x.down.1 ((Tb b).vec (s b ((Tb b).objAt (κ b x.down.1))))) x) (T.V' ∩ {x : T.i.X.Space | x.down.1 ∈ N}) := by
    have h1 : ∀ b, (Tb b).i.D.bundle.IsScPlusSectionOn (fun x' => (Tb b).Φ (s b ((Tb b).ψinv x'))) ((Tb b).V' ∩ (Tb b).ψinv ⁻¹' Ob b) := fun b => (Tb b).iso.isScPlusSectionOn_push (hs b) (hOb b)
    refine RetractBundle.isScPlusSectionOn_sum (E := T.i.X.Sp) (F := T.i.X.Fm) T.i.D.model ⟨_, T.i.X.center_mem⟩ (E' := fun b => (Tb b).i.X.Sp) (F' := fun b => (Tb b).i.X.Fm) (fun b => (Tb b).i.D.model) (fun b => ⟨_, (Tb b).i.X.center_mem⟩) h1
      (G := N ∩ {x | ∀ m, 0 ≤ x.1.1 m}) ⟨T.i.X.retr.relOpen.isPartialQuadrant, N, hN, rfl⟩ (κ := κ) hκ (A := A) hA hU (fun x hx => ⟨hx.2, fun m => ?_⟩) (fun b x hx => (hq b _ hx.2 x.down.2).choose) (fun b x hx => ?_) (fun x _ => rfl) fun x hx => ?_
    · exact r_nonneg x.down.2 m
    · obtain ⟨h, h2, h3⟩ := hq b _ hx.2 x.down.2
      exact ⟨h2, by rw [mem_preimage, ← (Tb b).objAt_of_mem h]; exact h3⟩
    · have h2 : ∀ b, (Tb b).vec (s b ((Tb b).objAt (κ b x.down.1))) = ((Tb b).Φ (s b ((Tb b).ψinv (ULift.up ⟨κ b x.down.1, (hq b _ hx.2 x.down.2).choose⟩)))).down.1.2 := fun b =>
        congrArg (fun y => (Tb b).vec (s b y)) ((Tb b).objAt_of_mem (hq b _ hx.2 x.down.2).choose)
      refine Eq.trans (T.i.D.fibMap_of_mem (Submodule.sum_mem _ fun b _ => ?_)) (Finset.sum_congr rfl fun b _ => congrArg _ (h2 b))
      obtain ⟨h, h3, h4⟩ := hq b _ hx.2 x.down.2
      refine hF b _ hx.2 x.down.2 h _ ?_
      have h5 := (Tb b).vec_mem (hOb b h4) ((hs b).1 _ h4)
      have h6 : (Tb b).pt ((Tb b).objAt (κ b x.down.1)) = ⟨κ b x.down.1, h⟩ := by rw [(Tb b).objAt_of_mem h, ChartTriv.pt, (Tb b).iso.base.right_inv _ h3]
      rwa [h6] at h5
  exact (T.isScPlusSectionOn_ofVec inter_subset_left key).mono (T.iso.base.isScSmoothOn.continuousOn.isOpen_inter_preimage T.iso.base.isOpen_source hNo) fun y hy => ⟨hy.1, T.iso.base.mapsTo hy.1, hy.2⟩

end SFT
