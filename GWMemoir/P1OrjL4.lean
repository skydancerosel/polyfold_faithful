import GWMemoir.P1OrjL3
import GWMemoir.P1OrjB1

/-!
# The forms along the stable maps near a glued point as forms along a smooth centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66), Theorem 1.8
(pp. 14–15) and Lemma 3.17, for the target `S²`.

Let `C` be a smooth centre `u : S² → S²`, `α` a stable map with domain `S²` and
`α ≅ ex(u, η)`.  A form `ζ` along `α` is represented over `η` by the blocks of
`Γ(ex(u, η), u)⁻¹ φ_* ζ`.

* `P1ollMod C z w α ζ`: `w` represents `ζ` over the point `z`; `P1ollMod.uniq`,
  `p1oll_mod_exists`, `P1ollMod.section`, `P1ollMod.cx`;
* `P1ollSec`: the sections along the identity of the maps near a point have sc-smooth blocks;
* **`p1oll_half`**: the two fibre maps between a chart and the forms along `u` near a glued point.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- The smooth diffeomorphisms of `S²`. -/
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. Forms along a stable map over a point of the model -/

section Mod

variable (C : P1ggCentre) {d : ℝ}

/-- **`w` represents the form `ζ` along `α` over `z`.** -/
def P1ollMod (z : C.W 0) (w : (p1olbFb C) 0) (α : StableMap omS2 3 3 d) (ζ : Form E2 α.dom) :
    Prop :=
  ∃ (φ : α.dom.Iso sphere3) (η : Section E2 sphere3), IsContSection C.u η ∧ IsRep η z.1 ∧
    (∀ y, ncM_localAddition.ex ⟨C.u y, η y⟩ = α.u (φ.symm.φ y)) ∧
    (∀ y : S2, (φ.symm.pullbackForm ζ : Form E2 sphere3) y ∈
      sphere3.antiLinearForms jStd (α.u (φ.symm.φ y)) y) ∧
    IsFormRep (A := C.A) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (p1ollRd C.u η (φ.symm.pullbackForm ζ)) w.1

variable {C} {α : StableMap omS2 3 3 d} {R : ℝ}

/-- A represented map in terms of any identification of its domain. -/
theorem p1oll_rep_any {z : p1ggcO C.W R} (h : p1ggcRep C R α z) (φ : α.dom.Iso sphere3) :
    ∃ η : Section E2 sphere3, IsContSection C.u η ∧ IsRep η z.down.1.1 ∧
      ∀ y, ncM_localAddition.ex ⟨C.u y, η y⟩ = α.u (φ.symm.φ y) := by
  obtain ⟨⟨η, hc, hr⟩, φ', hφ'⟩ := h
  refine ⟨η, hc, hr, fun y => ?_⟩
  have h1 := hφ' η hc hr (φ'.symm.φ y)
  rw [show φ'.φ (φ'.symm.φ y) = y from φ'.φ.apply_symm_apply y] at h1
  rw [h1, p1ol_iso_sub φ φ' y]

/-- The representing vector is unique. -/
theorem P1ollMod.uniq {z : C.W 0} {w w' : (p1olbFb C) 0} {ζ : Form E2 α.dom}
    (h : P1ollMod C z w α ζ) (h' : P1ollMod C z w' α ζ) : w = w' := by
  obtain ⟨φ, η, hc, hr, he, -, hw⟩ := h
  obtain ⟨φ', η', hc', hr', he', -, hw'⟩ := h'
  have e1 : η = η' := p1olb_rep_eq C hc hr hc' hr'
  have e2 : (φ.symm.pullbackForm ζ : Form E2 sphere3) = φ'.symm.pullbackForm ζ := by
    have h : φ.symm.φ = φ'.symm.φ := Diffeomorph.ext fun y => p1ol_iso_sub φ φ' y
    funext y
    change (ζ (φ.symm.φ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ.symm.φ y) =
      (ζ (φ'.symm.φ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ'.symm.φ y)
    rw [h]
  rw [← e1, ← e2] at hw'
  exact Subtype.ext (hw.unique hw')

/-- **Every vector of the fibre represents a form.** -/
theorem p1oll_mod_exists {z : p1ggcO C.W R} (h : p1ggcRep C R α z) (w : (p1olbFb C) 0) :
    ∃ ζ, P1ollMod C z.down.1 w α ζ := by
  obtain ⟨φ⟩ : Nonempty (α.dom.Iso sphere3) := ⟨h.2.choose⟩
  obtain ⟨η, hc, hr, he⟩ := p1oll_rep_any h φ
  obtain ⟨ϖ, ha, hw⟩ := p1olb_exists_form C w
  let ϑ : Form E2 sphere3 :=
    p1bvMl (fun y => ncM_localAddition.transport jStd (C.u y) (η y)) ϖ
  have e : (φ.symm.pullbackForm (φ.pullbackForm ϑ) : Form E2 sphere3) = ϑ := by
    rw [← NodalSurface.Iso.pullbackForm_trans]
    exact NodalSurface.Iso.pullbackForm_of_eq_id _ (fun y => φ.φ.apply_symm_apply y) ϑ
  refine ⟨φ.pullbackForm ϑ, φ, η, hc, hr, he, fun y => ?_, ?_⟩
  · rw [e, ← he y]
    refine (NodalSurface.mem_antiLinearForms _ _).2 fun v => ?_
    have h1 : jStd.J (C.u y) (ϖ y v) = -(ϖ y (jStdMap y v)) :=
      (NodalSurface.mem_antiLinearForms _ _).1 (ha y fun q hq => hq.elim) v
    have h2 : ∀ x : E2, ncM_localAddition.transport jStd (C.u y) (η y) (jStd.J (C.u y) x) =
        jStd.J (ncM_localAddition.ex ⟨C.u y, η y⟩)
          (ncM_localAddition.transport jStd (C.u y) (η y) x) := fun x =>
      congrArg (fun T : E2 →L[ℝ] E2 => T x) (ncM_localAddition.transport_comp_J jStd _ _)
    change jStd.J _ (ncM_localAddition.transport jStd (C.u y) (η y) (ϖ y v)) =
      -(ncM_localAddition.transport jStd (C.u y) (η y) (ϖ y (jStdMap y v)))
    rw [← h2, h1, map_neg]
  · rw [e]
    have e2 : p1ollRd C.u η ϑ = ϖ := funext fun y => ContinuousLinearMap.ext fun v =>
      p1oll_inv_tr _ _ _
    rw [e2]
    exact hw

/-- **`∂̄α` is represented by the section of the model.** -/
theorem p1oll_mod_section (G : GlueData C.A) {z : p1ggcO C.W R} (h : p1ggcRep C R α z)
    (hR : R ≤ p1olbRad C) :
    P1ollMod C z.down.1 (S2DegLin.s2F jStd C.hu C.hA G C.δ C.h0 C.hmono z.down.1) α
      (α.dbar jStd) := by
  obtain ⟨φ⟩ : Nonempty (α.dom.Iso sphere3) := ⟨h.2.choose⟩
  obtain ⟨η, hc, hr, he⟩ := p1oll_rep_any h φ
  have e : (φ.symm.pullbackForm (α.dbar jStd) : Form E2 sphere3) =
      sphere3.dbar jStd (α.u ∘ φ.symm.φ) := φ.symm.pullbackForm_dbar jStd α.u
  have e1 : (α.u ∘ φ.symm.φ : S2 → S2) = fun y => ncM_localAddition.ex ⟨C.u y, η y⟩ :=
    funext fun y => (he y).symm
  refine ⟨φ, η, hc, hr, he, fun y => ?_, ?_⟩
  · rw [e]
    exact NodalSurface.dbar_mem_antiLinearForms jStd sphere3 (α.u ∘ φ.symm.φ) y
  · have h1 := S2DegLin.s2F_rep_ball (J := jStd) (hu := C.hu) (hA := C.hA) (G := G) (δ := C.δ)
      (h0 := C.h0) (hmono := C.hmono) hc (x := z.down.1) (by
        rw [Metric.mem_ball, dist_zero_right]
        exact (p1ggc_lt z).trans_le (hR.trans (S2DegLin.s2EtaRad_le _ _ _))) hr
    rw [e]
    exact (congrArg (fun f : S2 → S2 => IsFormRep (A := C.A) (δ := C.δ) (h0 := C.h0)
      (hmono := C.hmono) (p1ollRd C.u η (sphere3.dbar jStd f))
      (S2DegLin.s2F jStd C.hu C.hA G C.δ C.h0 C.hmono z.down.1).1) e1).mpr h1

/-- **`-ζ ∘ j` is represented by the complex structure of the model.** -/
theorem P1ollMod.cx {z : C.W 0} {w : (p1olbFb C) 0} {ζ : Form E2 α.dom}
    (h : P1ollMod C z w α ζ) :
    P1ollMod C z (-(p1olbI C w)) α fun p => (ζ p).comp (α.dom.j.J p) := by
  obtain ⟨φ, η, hc, hr, he, ha, hw⟩ := h
  have e : (φ.symm.pullbackForm (fun p => (ζ p).comp (α.dom.j.J p)) : Form E2 sphere3) =
      fun y => (φ.symm.pullbackForm ζ y).comp (sphere3.j.J y) := by
    funext y
    exact congrArg (fun T : E2 →L[ℝ] E2 => (ζ (φ.symm.φ y)).comp T) (φ.symm.holo y).symm
  refine ⟨φ, η, hc, hr, he, fun y => ?_, ?_⟩
  · rw [e]
    have h1 := (NodalSurface.mem_antiLinearForms _ _).1 (ha y)
    exact (NodalSurface.mem_antiLinearForms _ _).2 fun v => h1 (sphere3.j.J y v)
  · rw [e]
    have h1 := (p1olbI_isRep C hw).smul (-1)
    have e1 : ((-1 : ℝ) • (fun y => -(p1ollRd C.u η (φ.symm.pullbackForm ζ) y).comp
        (sphere3.j.J y)) : Form E2 sphere3) =
        p1ollRd C.u η fun y => (φ.symm.pullbackForm ζ y).comp (sphere3.j.J y) := by
      funext y
      refine (neg_one_smul ℝ _).trans ?_
      rw [neg_neg]
      rfl
    rw [← e1, show (-(p1olbI C w)).1 = (-1 : ℝ) • (p1olbI C w).1 from (neg_one_smul ℝ _).symm]
    exact h1

end Mod

/-! ## 2. The fibre maps between a chart and the forms along `u` -/

section Half

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} (Φ : P1FibFam V) {d : ℝ}
  (ob : ULift.{1} O → StableMap omS2 3 3 d)
  (Rp : ∀ y : ULift.{1} O, p1fLU Φ y.down.1.1 → Form E2 (ob y).dom → Prop)
  (χ : S2D) (p : p1Conf3) (A' : SectionAtlas (E := E2) sphere3 ncMU)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)

/-- **The sections along the identity of the maps near `x` have sc-smooth blocks.** -/
def P1ollSec (x : ULift.{1} O) : Prop :=
  ∃ (G : Set ((parDom V W) 0)) (S : (parDom V W) 0 → (blocks A' δs h0s hmonos) 0),
    IsOpen G ∧ x.down.1 ∈ G ∧ IsScSmooth (E := parDom V W) (F := blocks A' δs h0s hmonos) G S ∧
    ∀ y : ULift.{1} O, y.down.1 ∈ G → ∀ φ : (ob y).dom.Iso sphere3,
      (∀ z, p1bvgT p φ z ∈ ncM_hemi (χ z)) ∧ IsRep (p1bvgXi χ (p1bvgT p φ)) (S y.down.1)

variable {Φ ob Rp χ p A' δs h0s hmonos}

/-- **The two fibre maps near a glued point.** -/
theorem p1oll_half (hχ : P1BvgHol χ) {hA' : DiscsInCharts A'} {C : P1ggCentre} {R : ℝ}
    {x : ULift.{1} O} {τ : ULift.{1} O → p1ggcO C.W R} {U : Set (ULift.{1} O)} (hU : IsOpen U)
    (hxU : x ∈ U) (hrep : ∀ y ∈ U, p1ggcRep C R (ob y) (τ y))
    (hS : P1ollSec ob χ p A' δs h0s hmonos x)
    (h1 : P1bvgOut Φ ob Rp χ p hA' δs h0s hmonos x)
    (h2 : P1bvgIn Φ ob Rp χ p hA' δs h0s hmonos x) :
    ∃ (G : Set ((parDom V W) 0)) (Ao : (parDom V W) 0 → Φ.X 0 →L[ℝ] (p1olbFb C) 0)
      (Bo : (parDom V W) 0 → (p1olbFb C) 0 →L[ℝ] Φ.X 0),
      IsOpen G ∧ x.down.1 ∈ G ∧ (∀ y : ULift.{1} O, y.down.1 ∈ G → y ∈ U) ∧
      P1BvFib G Ao ∧ P1BvFib G Bo ∧
      ∀ y : ULift.{1} O, y.down.1 ∈ G →
        (∀ v ζ, Rp y v ζ → P1ollMod C (τ y).down.1 (Ao y.down.1 v.1.down) (ob y) ζ) ∧
        ∀ w ζ, P1ollMod C (τ y).down.1 w (ob y) ζ →
          Φ.P y.down.1.1 0 (Bo y.down.1 w) = Bo y.down.1 w ∧
          ∀ v : p1fLU Φ y.down.1.1, v.1.down = Bo y.down.1 w → Rp y v ζ := by
  obtain ⟨G₁, S, hG₁, hx₁, hSs, hSr⟩ := hS
  obtain ⟨G₂, L₁, hG₂, hx₂, hL₁, H₁⟩ := h1
  obtain ⟨G₃, L₂, hG₃, hx₃, hL₂, H₂⟩ := h2
  have hinj : Topology.IsInducing fun y : ULift.{1} O => (y.down : (parDom V W) 0) :=
    Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
  obtain ⟨G₀, hG₀, hUG⟩ := hinj.isOpen_iff.1 hU
  have hmem : ∀ y : ULift.{1} O, y ∈ U ↔ y.down.1 ∈ G₀ := fun y => by rw [← hUG]; rfl
  -- the relation of the two readings
  have hrel : ∀ (y : ULift.{1} O) (φ : (ob y).dom.Iso sphere3) (η : Section E2 sphere3),
      (∀ z, p1bvgT p φ z ∈ ncM_hemi (χ z)) →
      (∀ z, ncM_localAddition.ex ⟨C.u z, η z⟩ = (ob y).u (φ.symm.φ z)) → ∀ z : S2,
      p1Mob p (ncM_localAddition.ex ⟨ncMU z, p1bvgXi χ (p1bvgT p φ) z⟩) =
        ncM_localAddition.ex ⟨C.u (χ.symm z), η (χ.symm z)⟩ := fun y φ η hh he z => by
    rw [p1bvgXi_ex hh, p1bvgT, p1Mob_p1MobInv]
    exact (he (χ.symm z)).symm
  have hcT : ∀ (y : ULift.{1} O) (φ : (ob y).dom.Iso sphere3), Continuous (p1bvgT p φ) :=
    fun y φ => (p1MobAut p).smooth_ψ.continuous.comp
      ((ob y).continuous.comp φ.symm.φ.continuous)
  obtain ⟨φ₀⟩ : Nonempty ((ob x).dom.Iso sphere3) := ⟨(hrep x hxU).2.choose⟩
  obtain ⟨η₀, -, -, he₀⟩ := p1oll_rep_any (hrep x hxU) φ₀
  obtain ⟨hh₀, hr₀⟩ := hSr x hx₁ φ₀
  obtain ⟨G', hG', hx', -, Ao, Bo, hAo, hBo, H⟩ := p1oll_change C.hu C.hA C.δ C.h0 C.hmono χ p hA'
    δs h0s hmonos hG₁ hx₁ hSs (p1bvgXi_cont (hcT x φ₀) hh₀) hr₀ (fun z => by
      rw [hrel x φ₀ η₀ hh₀ he₀ z]
      exact ncM_ex_mem_hemi _ _)
  set G : Set ((parDom V W) 0) := (G' ∩ G₁) ∩ (G₂ ∩ (G₃ ∩ G₀)) with hGdef
  have hGo : IsOpen G := (hG'.inter hG₁).inter (hG₂.inter (hG₃.inter hG₀))
  refine ⟨G, fun u => (Ao u).comp (L₁ u), fun u => (L₂ u).comp (Bo u), hGo,
    ⟨⟨hx', hx₁⟩, hx₂, hx₃, (hmem x).1 hxU⟩, fun y hy => (hmem y).2 hy.2.2.2,
    P1BvFib.comp hGo (hAo.mono hGo fun _ h => h.1.1) (hL₁.mono hGo fun _ h => h.2.1),
    P1BvFib.comp hGo (hL₂.mono hGo fun _ h => h.2.2.1) (hBo.mono hGo fun _ h => h.1.1),
    fun y hy => ⟨fun v ζ hv => ?_, fun w ζ hw => ?_⟩⟩
  · obtain ⟨φ, hh, Ki, hK, -, ha, hr⟩ := H₁ y hy.2.1 v ζ hv
    obtain ⟨η, hc, hrη, he⟩ := p1oll_rep_any (hrep y ((hmem y).2 hy.2.2.2)) φ
    refine ⟨φ, η, hc, hrη, he, ha, ?_⟩
    refine (H y.down.1 hy.1.1 _ η (p1bvgXi_cont (hcT y φ) hh) (hSr y hy.1.2 φ).2
      (hrel y φ η hh he) Ki hK _).1 (p1ollRd_anti fun z => ?_) _ hr
    rw [he z]
    exact ha z
  · obtain ⟨φ, η, hc, hrη, he, ha, hr⟩ := hw
    obtain ⟨hh, hrξ⟩ := hSr y hy.1.2 φ
    obtain ⟨Ki, hK, hK'⟩ := p1bvg_exists_Ki p (p1bvgXi χ (p1bvgT p φ))
    refine H₂ y hy.2.2.1 _ ζ ⟨φ, hh, Ki, hK, hK', ha, ?_⟩
    refine (H y.down.1 hy.1.1 _ η (p1bvgXi_cont (hcT y φ) hh) hrξ
      (hrel y φ η hh he) Ki hK _).2 (p1bvg_mz_anti hK hK' fun z => ?_) _ hr
    rw [p1bvgXi_ex hh, p1bvgT, p1Mob_p1MobInv]
    exact zy_anti_pull jStd _ χ.symm hχ.symm (ha _)

end Half

end GWMemoir
