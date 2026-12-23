import GWMemoir.P1WId24

/-!
# The values at the nodal points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 4, for
`Z̄_{0,3}(ℙ¹, [ℙ¹])`: whether a vector of a fibre of `W` represents a form `ζ` does not depend on
the values of `ζ` at the nodal points.

* `P1WiNul X Rep`: with `ζ` the vector `v` represents the form `p1wiOff X ζ`, equal to `ζ` off the
  nodal points and `0` there;
* **`p1wi_nul_tree`**: this holds for a tree of spheres;
* **`p1wi_nul_glu`**, `p1wi_B10_nul`, `p1wi_B01_nul`: it holds at the points `(a₁, 0)`, `(0, a₂)` of
  the corner charts;
* **`p1wi_nul_all`**: it holds at every point of every chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- **The relation does not see the values at the nodal points.** -/
def P1WiNul {m : ℕ} (X : NodalSurface m) {L : Type*} (Rep : L → Form E2 X → Prop) : Prop :=
  ∀ v ζ, Rep v ζ → Rep v (p1wiOff X ζ)

lemma p1wi_off_anti {m : ℕ} {X : NodalSurface m} {u : X.S → S2} {ζ : Form E2 X} {x : X.S}
    (h : ζ x ∈ X.antiLinearForms jStd (u x) x) :
    p1wiOff X ζ x ∈ X.antiLinearForms jStd (u x) x := by
  by_cases hx : x ∈ X.nodalPts
  · rw [p1wi_off_zero _ hx]; exact Submodule.zero_mem _
  · rwa [p1wi_off_eq _ hx]

/-! ## 1. Changes of the surface -/

section Cast

variable {L : Type 1} [AddCommGroup L] [Module ℝ L] {g₀ : L} {J : L → L}

lemma P1WiNul.congr {L : Type*} {m : ℕ} {X : NodalSurface m} {Rep Rep' : L → Form E2 X → Prop}
    (h : P1WiNul X Rep) (e : ∀ v ζ, Rep v ζ ↔ Rep' v ζ) : P1WiNul X Rep' :=
  fun v ζ hv => (e _ _).1 (h v ζ ((e _ _).2 hv))

theorem p1wi_nul_smooth {L : Type*} {m : ℕ} {X : NodalSurface m} (h : ∀ x, x ∉ X.nodalPts)
    (Rep : L → Form E2 X → Prop) : P1WiNul X Rep := fun v ζ hv => by
  have e : p1wiOff X ζ = ζ := funext fun x => p1wi_off_eq _ (h x)
  rwa [e]

theorem p1wi_nul_eq {m : ℕ} {d : ℝ} {α α' : StableMap omS2 m 3 d} (h : α = α')
    (P : P1Bz10At L g₀ J α'.dom α'.u) (H : P1WiNul α'.dom P.Rep) :
    P1WiNul α.dom (p1bz13Eq h P).Rep := by subst h; exact H

theorem p1wi_nul_map {m : ℕ} {X : NodalSurface m} {u u' : X.S → S2} (h : u' = u)
    (P : P1Bz10At L g₀ J X u) (H : P1WiNul X P.Rep) : P1WiNul X (p1bz13Map h P).Rep := by
  subst h; exact H

theorem p1wi_nul_eqmap {m : ℕ} {d : ℝ} {α α' : StableMap omS2 m 3 d} (h : α = α')
    {u : α'.dom.S → S2} (hu : α'.u = u) (P : P1Bz10At L g₀ J α'.dom u)
    (H : P1WiNul α'.dom P.Rep) : P1WiNul α.dom (p1bz13Eq h (p1bz13Map hu P)).Rep := by
  subst h; subst hu; exact H

theorem p1wi_nul_cast {m : ℕ} {d : ℝ} {α α' : StableMap omS2 m 3 d} (h : α = α')
    (e : P1Bz10At L g₀ J α.dom α.u = P1Bz10At L g₀ J α'.dom α'.u)
    (P : P1Bz10At L g₀ J α'.dom α'.u) (H : P1WiNul α'.dom P.Rep) :
    P1WiNul α.dom (Eq.mpr e P).Rep := by subst h; exact H

/-- The marked points play no role. -/
theorem p1wi_nul_forget {L : Type*} {m n : ℕ} {X : NodalSurface m} (ι : Fin n ↪ Fin m)
    {Rep : L → Form E2 X → Prop} (H : P1WiNul X Rep) : P1WiNul (X.forgetMarked ι) Rep := H

theorem p1wi_nul_set {L : Type*} {m n : ℕ} {X : NodalSurface m} (z : Fin n → X.S)
    (hz : Injective z) (hzn : ∀ i, ∀ p ∈ X.nodes, z i ∉ p)
    {Rep : L → Form E2 X → Prop} (H : P1WiNul X Rep) : P1WiNul (X.setMarked z hz hzn) Rep := H

theorem p1wi_nul_two {L : Type*} {Rep : L → Form E2 sphTree2.X → Prop}
    (H : P1WiNul sphTree2.X Rep) : P1WiNul twoSpheres Rep := by
  have hn : ∀ x : S22, x ∈ sphTree2.X.nodalPts ↔ x ∈ twoSpheres.nodalPts := fun x => by
    rw [p1nb_nodalPts]; exact Iff.rfl
  intro v ζ hv
  have e : p1wiOff sphTree2.X ζ = p1wiOff twoSpheres ζ := funext fun x => by
    by_cases hx : x ∈ twoSpheres.nodalPts
    · exact (p1wi_off_zero _ ((hn x).2 hx)).trans (p1wi_off_zero (X := twoSpheres) _ hx).symm
    · exact (p1wi_off_eq _ fun h => hx ((hn x).1 h)).trans
        (p1wi_off_eq (X := twoSpheres) _ hx).symm
  exact e ▸ H v ζ hv

theorem p1wi_nul_obj0 {l κ : ℂ} (h : P1TripLam l κ) (d : ℝ) {U : twoSpheres.S → S2}
    (hr : P1NReg0 d U) (har : P1NArea0 U) {α : StableMap omS2 5 3 d}
    (hα : α = p1toObj0 h d U hr har) {U' : sphTree2.X.S → S2} (hU : U = U')
    (P : P1Bz10At L g₀ J sphTree2.X U')
    (hs : ∀ x, (α.dom.forgetMarked p1TripLab).IsUnstableComponent x → 0 < α.dom.area omS2 α.u x)
    (H : P1WiNul sphTree2.X P.Rep) :
    P1WiNul (α.forgetMarked p1TripLab hs).dom
      (p1bz13Eq hα (p1bx24ObjP h d hr har (p1bz13Map (X := twoSpheres) hU (p1bz13Two P)))).Rep := by
  subst hα; subst hU
  exact p1wi_nul_two H

end Cast

/-! ## 2. The blocks -/

section Blk

variable {m : ℕ} {X : NodalSurface m} {u : X.S → S2} {A : SectionAtlas (E := E2) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The blocks do not see the values at the nodal points.** -/
theorem p1wi_rep_off (hA : P1WiAtl A) {ξ ξ' : Form E2 X} (h : ∀ x ∉ X.nodalPts, ξ x = ξ' x)
    {v : (fibreBlocks A δ h0 hmono) 0} (hv : IsFormRep ξ v) : IsFormRep ξ' v := by
  have key : (∀ i d k, formDiscRep A i d k ξ = formDiscRep A i d k ξ') ∧
      ∀ j k, formNeckRep A j k ξ = formNeckRep A j k ξ' := by
    refine ⟨fun i d k => funext fun p => ?_, fun j k => funext fun p => ?_⟩
    · by_cases hp : discCut p = 0
      · simp only [formDiscRep, hp, zero_mul]
      · have h1 := h _ (hA.disc i p (p1wi_disc_sub (discD_of_discCut_ne hp)))
        simp only [formDiscRep, GWMemoir.formAt, h1]
    · by_cases hp : A.s0 j ≤ p.1
      · have h1 := h _ (hA.pol j p hp)
        simp only [formNeckRep, NodalSurface.formInPolar, h1]
      · push Not at hp
        simp only [formNeckRep, Real.smoothTransition.zero_of_nonpos
          (show p.1 - A.s0 j ≤ 0 by linarith), zero_mul]
  exact ⟨fun i d k => key.1 i d k ▸ hv.1 i d k, fun j k => key.2 j k ▸ hv.2 j k⟩

end Blk

/-! ## 3. A tree of spheres -/

theorem p1wi_nul_tree {m : ℕ} {T : SphTree m} {c : NTCentre T} (C : NTChart T c)
    (η : Section E2 T.X) (N : HolAutS2) {L : Type*} (rd : L → (ntFib C) 0)
    {Rep : L → Form E2 T.X → Prop} (hRep : ∀ v ζ, Rep v ζ ↔
      (∀ z, ζ z ∈ T.X.antiLinearForms jStd (N.φ (C.L.ex ⟨c.fold z, η z⟩)) z) ∧
      ∀ Ki : T.X.S → E2 →L[ℝ] E2,
        (∀ z, ((N.d (C.L.ex ⟨c.fold z, η z⟩)).comp (C.L.transport jStd (c.fold z) (η z))).comp
          (Ki z) = ContinuousLinearMap.id ℝ E2) →
        (∀ z, (Ki z).comp ((N.d (C.L.ex ⟨c.fold z, η z⟩)).comp
          (C.L.transport jStd (c.fold z) (η z))) = ContinuousLinearMap.id ℝ E2) →
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          (fun z => (Ki z).comp (ζ z)) (rd v).1) : P1WiNul T.X Rep := fun v ζ hv => by
  obtain ⟨h1, h2⟩ := (hRep v ζ).1 hv
  refine (hRep _ _).2 ⟨fun z => p1wi_off_anti (u := fun z => N.φ (C.L.ex ⟨c.fold z, η z⟩)) (h1 z),
    fun Ki h3 h4 => p1wi_rep_off (p1wi_atl_tree C) (fun x hx => ?_) (h2 Ki h3 h4)⟩
  rw [p1wi_off_eq _ hx]

/-! ## 4. One node -/

section Glu

variable {C : NTChart chain3 ntCentre3}

local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

theorem p1wi_nul_glu {a : Fin chain3.k → ℂ} {m : ℕ} {X : NodalSurface m} {G : X.S → S2}
    {s : (ntFib C) 0} (Q : P1byGl C a X G s)
    (hQa : ∀ g g', Q.B (g + g') = Q.B g + Q.B g')
    (hQ0 : ∀ ν : Form E2 X, (∀ x ∉ X.nodalPts, ν x = 0) → ∀ x ∉ chain3.X.nodalPts, Q.B ν x = 0)
    (N : HolAutS2) {L : Type*} (rd : L → (ntFib C) 0) {Rep : L → Form E2 X → Prop}
    (hRep : ∀ v ζ, Rep v ζ ↔
      (∀ y : X.S, (jStd.J (N.φ (G y))).comp (ζ y) = -((ζ y).comp (X.j.J y))) ∧
        repC (Q.B (p1byDi N G ζ)) (rd v).1) : P1WiNul X Rep := fun v ζ hv => by
  obtain ⟨h1, h2⟩ := (hRep v ζ).1 hv
  refine (hRep _ _).2 ⟨fun y => ?_, p1wi_rep_off (p1wi_atl_tree C) (fun x hx => ?_) h2⟩
  · by_cases hy : y ∈ X.nodalPts
    · rw [p1wi_off_zero _ hy, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp,
        neg_zero]
    · rw [p1wi_off_eq _ hy]; exact h1 y
  · set ν : Form E2 X := fun y => p1byDi N G ζ y - p1byDi N G (p1wiOff X ζ) y with hν
    have e : p1byDi N G ζ = p1byDi N G (p1wiOff X ζ) + ν := funext fun y => by
      simp only [Pi.add_apply, hν, add_sub_cancel]
    have h3 := hQ0 ν (fun y hy => by
      simp only [hν, p1byDi, p1wi_off_eq _ hy]; exact sub_self _) x hx
    rw [e, hQa, Pi.add_apply, h3, add_zero]

variable {η : Section E2 chain3.X} (hη : ∀ y, IsUnit (p1byLg η y)) {b : ℂ} (hb : b ∈ t4kΛ)

lemma p1wi_B_zero_inl {a : ℂ} (T : P1Bu1Tr E2 a) {g : Form E2 sphere3} {z : S2} (h : g z = 0) :
    T.B g (Sum.inl z) = 0 := by
  by_cases hc : T.χ z = 1
  · rw [T.B_inl_of_eq hc, h, ContinuousLinearMap.comp_zero, smul_zero,
      ContinuousLinearMap.comp_zero]
  · rw [T.B_inl_of_ne hc, h, ContinuousLinearMap.comp_zero]

lemma p1wi_t4kI_pt2 {a : ℂ} (ha : a ∈ t4kΛ) {z : S2} : t4kI a z = pt 2 ↔ z = -pt 2 :=
  ⟨fun h => by rw [← t4kI_invol ha z, h, t4kI_pt2 ha], fun h => by rw [h, t4kI_neg ha]⟩

lemma p1wi_t4kI_neg {a : ℂ} (ha : a ∈ t4kΛ) {z : S2} : t4kI a z = -pt 2 ↔ z = pt 2 :=
  ⟨fun h => by rw [← t4kI_invol ha z, h, t4kI_neg ha], fun h => by rw [h, t4kI_pt2 ha]⟩

/-- The splitting of type `10` of a form supported at the nodal points. -/
theorem p1wi_B10_nul {ν : Form E2 twoSpheres} (hν : ∀ x ∉ twoSpheres.nodalPts, ν x = 0)
    (x : chain3.X.S) (hx : x ∉ chain3.X.nodalPts) : p1byB10 hη hb ν x = 0 := by
  have hg : ∀ z : S2, z ≠ pt 2 → zwPull (p1byS2 b).symm (p1byL ν) z = 0 := fun z hz => by
    have h1 : ν (Sum.inl ((p1byS2 b).symm z)) = 0 := hν _ fun h =>
      hz (p1wi_S_symm_pt2.1 ((p1wi_tw (w := true)).1 h))
    refine ContinuousLinearMap.ext fun w => ?_
    exact congrArg (fun L : E2 →L[ℝ] E2 => L (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1byS2 b).symm z w)) h1
  obtain ⟨w, z, rfl⟩ := NTSph.exists_comp x
  fin_cases w
  · exact p1wi_B_zero_inl _ (hg z fun h => hx (p1wi_ch0.2 h))
  · exact p1brc8_B_inr _ (Or.inl (hg _ fun h => hx (p1wi_ch1.2 (Or.inl ((p1wi_t4kI_pt2 hb).1 h)))))
  · have h1 : ν (Sum.inr z) = 0 := hν _ fun h => hx (p1wi_ch2.2 ((p1wi_tw (w := false)).1 h))
    refine ContinuousLinearMap.ext fun w => ?_
    exact (congrArg (fun L : E2 →L[ℝ] E2 => (_ : E2 →L[ℝ] E2) (L w)) h1).trans (map_zero _)

/-- The splitting of type `01` of a form supported at the nodal points. -/
theorem p1wi_B01_nul {ν : Form E2 twoSpheres} (hν : ∀ x ∉ twoSpheres.nodalPts, ν x = 0)
    (x : chain3.X.S) (hx : x ∉ chain3.X.nodalPts) : p1byB01 hη hb ν x = 0 := by
  have hg : ∀ z : S2, z ≠ -pt 2 → p1byRot (p1byR ν) z = 0 := fun z hz => by
    have h1 : ν (Sum.inr (gwIso_R z)) = 0 := hν _ fun h =>
      hz (p1wi_R_pt2.1 ((p1wi_tw (w := false)).1 h))
    refine ContinuousLinearMap.ext fun w => ?_
    exact congrArg (fun L : E2 →L[ℝ] E2 => L (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z w)) h1
  obtain ⟨w, z, rfl⟩ := NTSph.exists_comp x
  fin_cases w
  · have h1 : ν (Sum.inl z) = 0 := hν _ fun h => hx (p1wi_ch0.2 ((p1wi_tw (w := true)).1 h))
    refine ContinuousLinearMap.ext fun w => ?_
    exact (congrArg (fun L : E2 →L[ℝ] E2 => (_ : E2 →L[ℝ] E2) (L w)) h1).trans (map_zero _)
  · have h1 := p1wi_B_zero_inl (p1byT1 hη hb) (hg (gwIso_R z) fun h =>
      hx (p1wi_ch1.2 (Or.inr (p1wi_R_neg.1 h))))
    refine ContinuousLinearMap.ext fun w => ?_
    exact congrArg (fun L : E2 →L[ℝ] E2 => L (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z w)) h1
  · exact p1brc8_B_inr _ (Or.inl (hg _ fun h => hx (p1wi_ch2.2 ((p1wi_t4kI_neg hb).1 h))))

end Glu

end GWMemoir
