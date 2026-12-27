import SFT.Building.NeckPatch
import SFT.Perturbation.ProductPositionOnto
import SFT.Invariance.MarkedOpen

/-!
# Forms which vanish on a part of the surface

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12–14, §18.3.

The surface of the centre of a chart is the disjoint union of the connected noded surfaces `Y_c`; the connected parts of the glued buildings correspond to the indices `c`.

* `ChartData.offFc c`: the smooth forms which vanish near the punctures and the nodal points and are `0` on `Y_c`.
* **`ChartTriv.form_offSec_eq_zero`**: the forms of the sections `Γ(·, η)`, `η ∈ offFc c`, are `0` on the part `c`.
* **`ChartTriv.mem_closure_offSubc`**: the values of these sections at an object without interfaces are dense in the vectors whose forms are `0` on the part `c`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor StrongBundle MPolyfold

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem.EndBundle Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

namespace ChartData

variable {X : ChartData δ}

/-- The indicator function of a set of indices is smooth. -/
theorem contMDiff_index (g : X.I → ℝ) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun y : X.Srf.S => g y.1) := fun y => by
  refine (contMDiffAt_const (c := g y.1)).congr_of_eventuallyEq ?_
  filter_upwards [(NodedSurface.isClopen_fst (Y := X.Y) y.1).2.mem_nhds rfl] with z hz
  exact congrArg g hz

variable (X) in
/-- **The forms of `offF` which are `0` on the part `c`.** -/
def offFc (c : X.I) : Submodule ℝ (X.Fm 0) where
  carrier := {η | η ∈ X.offF ∧ ∀ y : X.Srf.S, y.1 = c → evF 0 y η = 0}
  add_mem' h h' := ⟨X.offF.add_mem h.1 h'.1, fun y hy => by rw [map_add, h.2 y hy, h'.2 y hy, add_zero]⟩
  zero_mem' := ⟨X.offF.zero_mem, fun _ _ => map_zero _⟩
  smul_mem' r _ h := ⟨X.offF.smul_mem r h.1, fun y hy => by rw [map_smul, h.2 y hy, smul_zero]⟩

theorem offFc_le (c : X.I) : X.offFc c ≤ X.offF := fun _ h => h.1

/-- **Multiplication with a function of the index** on the forms; it preserves `offF`. -/
theorem exists_indexOp (g : X.I → ℝ) : ∃ T : X.Fm 0 →L[ℝ] X.Fm 0, (∀ η (y : X.Srf.S), evF 0 y (T η) = g y.1 • evF 0 y η) ∧ ∀ η ∈ X.offF, T η ∈ X.offF := by
  obtain ⟨χ, hχ⟩ := exists_fnForm (B := X.Wt.cxBundle (RN X.N)) (contMDiff_index g) (ℓ := 2) le_rfl
  refine ⟨χ 0, fun η y => hχ 0 η y, fun η hη => ?_⟩
  have h : EndSystem.EndBundle.IsOffForm (X.Wt.cxBundle (RN X.N)) fun y => EndSystem.EndBundle.ev (X.Wt.cxBundle (RN X.N)) le_rfl 0 y η := hη
  have h1 : EndSystem.EndBundle.IsOffForm (X.Wt.cxBundle (RN X.N)) fun y => EndSystem.EndBundle.ev (X.Wt.cxBundle (RN X.N)) le_rfl 0 y (χ 0 η) := by
    refine ⟨((X.Wt.cxBundle (RN X.N)).ev_mem_forms (χ 0 η)).1, fun y hy => ?_, fun y hy => ?_⟩
    · have h2 : SmNear (fun y : X.Srf.S => g y.1) y := Eventually.of_forall fun z => contMDiff_index g z
      refine SmNear.congr (h2.smul (h.smooth y hy)) (Eventually.of_forall fun z => ?_)
      beta_reduce
      rw [hχ]; rfl
    · filter_upwards [h.zero y hy] with z hz
      rw [hχ, hz, smul_zero]
  exact h1

/-- At the centre `ρ_a` is the identity. -/
theorem hatRho_center (η : X.Fm 0) : hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar X.center.1) 0 η = η := by
  have h0 : (hatPar X.center.1 : X.Srf.nodes → ℂ) = 0 := funext fun i => BuildingFamily.glPar_zero X.v₀ i.1
  rw [h0]
  exact X.Nk.hatOp_zero _ le_rfl (crdCx X.N) X.hβ 0 η

/-- The points of the part `c` of a glued building come from `Y_c`. -/
theorem deep_index (p : X.Sp 0) (c : X.I) {ζ : (MultiDisks.glued X.𝓕.𝔅.𝒟 (gluePar p.1) (X.𝓕.agrees_parO p)).S} (h : ζ.1 = c) : ζ ∈ deep p {y : X.Srf.S | y.1 = c} := by
  intro y _ hy
  subst hy
  exact h

namespace FormData

variable (D : X.FormData)

/-- **The form `Γ(p, η)` is `0` on the part `c`**, if `η` is `0` on `Y_c`. -/
theorem offForm_index {η : X.Fm 0} {p : X.O} (h : hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar p.1.1) 0 η = η) {c : X.I} (hc : ∀ y : X.Srf.S, y.1 = c → evF 0 y η = 0) (ζ : (glued p.1 p.2).dom.S) (hζ : ζ.1 = c) : (D.offForm η p).1 ζ = 0 :=
  D.offForm_vanish h (S := {y : X.Srf.S | y.1 = c}) hc ζ (deep_index p.1 c hζ)

/-- Multiplication with a function of the index. -/
theorem offForm_smul_index {η η' : X.Fm 0} {p : X.O} (h : hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar p.1.1) 0 η = η) (h' : hatRho X.𝓕.𝔅 X.hB X.hβ (hatPar p.1.1) 0 η' = η') {g : X.I → ℝ} (hg : ∀ y : X.Srf.S, evF 0 y η' = g y.1 • evF 0 y η)
    (ζ : (glued p.1 p.2).dom.S) : (D.offForm η' p).1 ζ = g ζ.1 • (D.offForm η p).1 ζ := by
  obtain ⟨(y : X.Srf.S), hy, rfl⟩ := ((neckGluing_building X.𝓕.𝔅 X.L X.hB (X.𝓕.agrees_parO p.1) (mem_hatDom p.2) (D.good p.1 p.2).free (isBuilding p.2)).cover_mid (hatPar_mem (mem_hatDom p.2))).surj ζ
  have hyd : y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar p.1.1) := by
    rw [← below_eq_dom X.𝓕.𝔅 X.hB (mem_hatDom p.2)]; exact EndSystem.Necks.NeckGluing.mid_subset (hatPar_mem (mem_hatDom p.2)) hy
  refine ContinuousLinearMap.ext fun v => ?_
  obtain ⟨v, rfl⟩ := (MultiDisks.D_bijective (X.𝓕.agrees_parO p.1) hyd).2 v
  have h1 := D.offForm_apply h hy v
  have h2 := D.offForm_apply h' hy v
  rw [hg y, _root_.smul_apply, map_smul, ← h1, ← map_smul] at h2
  exact embC_injective D.proper J.Jtilde _ h2

end FormData

end ChartData

variable {𝒞 : ChartData δ → Prop}
  [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)}

namespace ChartTriv

variable {x : a.S.A.Obj} (T : ChartTriv a x)

/-- **The forms of the sections are `0` on the part `c`.** -/
theorem form_offSec_eq_zero {c : T.i.X.I} {η : T.i.X.Fm 0} (hη : η ∈ T.i.X.offFc c) {y : a.S.A.Obj} (hy : y ∈ T.V) (h : hatRho T.i.X.𝓕.𝔅 T.i.X.hB T.i.X.hβ (hatPar (T.pt y).1.1) 0 η = η)
    (w : a.S.A.P ⁻¹' {y}) (hw : w.1 = T.offSec η y) (ζ : (T.bld y).dom.S) (hζ : ζ.1 = c) : (T.form y w).1 ζ = 0 := by
  rw [T.form_offSec η hy w hw]
  exact T.i.D.offForm_index h hη.2 ζ hζ

/-- **The values at `x`** of the sections of the forms of `offFc c`. -/
def offSubc (c : T.i.X.I) : Submodule ℝ (a.S.A.P ⁻¹' {x}) := ((T.i.X.offFc c).map (T.i.D.offFormL (T.pt x))).comap (T.form x)

theorem mem_offSubc_iff {c : T.i.X.I} (w : a.S.A.P ⁻¹' {x}) : w ∈ T.offSubc c ↔ ∃ η ∈ T.i.X.offFc c, T.offSec η x = w.1 := by
  constructor
  · rintro ⟨η, hη, h⟩
    refine ⟨η, hη, congrArg Subtype.val (T.form_injective T.mem (a₁ := ⟨T.offSec η x, T.isSection_offSec η x⟩) (a₂ := w) ?_)⟩
    rw [T.form_offSec η T.mem _ rfl]; exact h
  · rintro ⟨η, hη, h⟩
    exact ⟨η, hη, (T.form_offSec η T.mem w h.symm).symm⟩

/-- **They are dense in the vectors over `x` whose forms are `0` on the part `c`**, if `x` is the centre of the chart. -/
theorem mem_closure_offSubc (hT : T.ψ x = T.i.X.centerPt) (c : T.i.X.I) (w : a.S.A.P ⁻¹' {x}) (hwc : ∀ ζ : (T.bld x).dom.S, ζ.1 = c → (T.form x w).1 ζ = 0) :
    (w : a.S.A.W) ∈ closure (Subtype.val '' (T.offSubc c : Set (a.S.A.P ⁻¹' {x}))) := by
  classical
  have hw : a.S.A.P w.1 = x := w.2
  have h1 : T.i.D.proj (T.Φ w) = T.ψ x := (T.iso.covers (by rw [hw]; exact T.mem)).trans (congrArg T.ψ hw)
  have hret : Continuous fun ξ : T.i.X.Fm 0 => T.i.D.model.retSec ξ (T.ψ x) :=
    continuous_uliftUp.comp ((continuous_const.prodMk (T.i.D.model.fibMap (T.ψ x).down).continuous).subtype_mk _)
  have hcont : Continuous fun ξ : T.i.X.Fm 0 => T.Φinv (T.i.D.model.retSec ξ (T.ψ x)) :=
    T.iso.zero.isScSmoothOn_inv.continuousOn.comp_continuous hret fun ξ => T.iso.base.mapsTo T.mem
  set ξ : T.i.X.Fm 0 := (T.Φ w).down.1.2 with hξ
  have h2 : T.i.D.model.retSec ξ (T.ψ x) = T.Φ w := by
    have h3 : ∀ k : T.i.D.Total, T.i.D.model.retSec k.down.1.2 (T.i.D.proj k) = k := fun k => by
      refine ULift.ext _ _ (Subtype.ext (Prod.ext rfl ?_))
      exact T.i.D.model.mem_fib.1 ((T.i.D.model.mem_K_iff_fib k.down.2.1).1 k.down.2)
    rw [← h1]; exact h3 _
  have h4 : T.Φinv (T.i.D.model.retSec ξ (T.ψ x)) = w := by rw [h2]; exact T.iso.zero.left_inv w.1 (show a.S.A.P w.1 ∈ T.V by rw [hw]; exact T.mem)
  have hρ : ∀ η : T.i.X.Fm 0, hatRho T.i.X.𝓕.𝔅 T.i.X.hB T.i.X.hβ (hatPar (T.pt x).1.1) 0 η = η := by
    have h5 : (T.pt x).1 = T.i.X.center := congrArg (fun p : T.i.X.Space => p.down.1) hT
    rw [h5]; exact hatRho_center
  obtain ⟨S, hS, hS'⟩ := exists_indexOp (X := T.i.X) fun c' => if c' = c then 0 else 1
  -- the part of `ξ` off `c` gives the same vector
  have h6 : T.offSec (S ξ) x = w.1 := by
    refine congrArg Subtype.val (T.form_injective T.mem (a₁ := ⟨T.offSec (S ξ) x, T.isSection_offSec _ x⟩) (a₂ := w) ?_)
    have h7 : T.form x w = T.i.D.offForm ξ (T.pt x) := T.form_offSec ξ T.mem w (by rw [T.offSec_of_mem ξ T.mem, h4])
    rw [T.form_offSec _ T.mem _ rfl, h7]
    refine Subtype.ext (funext fun ζ => ?_)
    refine (T.i.D.offForm_smul_index (g := fun c' => if c' = c then 0 else 1) (hρ ξ) (hρ (S ξ)) (hS ξ) ζ).trans ?_
    by_cases hζ : ζ.1 = c
    · rw [if_pos hζ, zero_smul, ← h7]; exact (hwc ζ hζ).symm
    · rw [if_neg hζ, one_smul]
  rw [← h6, T.offSec_of_mem _ T.mem]
  refine closure_mono ?_ ((hcont.comp S.continuous).continuousWithinAt.mem_closure_image (dense_offF ξ))
  rintro _ ⟨η, hη, rfl⟩
  exact ⟨⟨T.offSec (S η) x, T.isSection_offSec (S η) x⟩, (T.mem_offSubc_iff _).2 ⟨S η, ⟨hS' η hη, fun y hy => by rw [hS, if_pos hy, zero_smul]⟩, rfl⟩, T.offSec_of_mem _ T.mem⟩

end ChartTriv

end SFT
