import GWMemoir.P1BunY4
import GWMemoir.P1BunZ13

/-!
# Realisations from a gluing of forms on the chain, and the two edges of the chain

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (pp. 7–8: the fibre of
`W` over a stable map and `∂̄_J`), §2.4 (Theorem 2.50, pp. 49–52), (4.18) (p. 116) and Theorem 1.12
(p. 9), for the corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`.

* `P1byGl`: a gluing `H` of forms on the chain along a map `G` on a nodal surface, with inverse
  `B` on the fibre: `H B = 1`, `B H = 1 - τ_a`, linear for the complex structures on both sides,
  and `B (∂̄G)` represents the section;
* **`p1byGlu`**: such a gluing gives a realisation (`P1Bz10At`) along `N ∘ G`, `N` a holomorphic
  automorphism of `ℙ¹`;
* `p1byLg`: the transport `Γ(u(y), c(y))` along `u = exp_c(η)`; `p1by_Li_ghost`: on the ghosts its
  inverse is the change of charts from `u(y)` to `e₂`;
* `p1byFr0`, `p1byFr1`: the frames at the two nodes, `W₁ = (u_A, u_B)`, `W₂ = (u_B ∘ r, u_C)`;
* **`p1by_UTQ0`**, **`p1by_UTQ1`**: `U (1 - π̂_a) Q` at the two nodes is the reading of the summands
  of `τ_a` (`p1byTau0`, `p1byTau1`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

open Neck (isCutoff_stdCutoff stdCutoff glLength glTwist βa)

local notation "NN" => Fin (Module.finrank ℝ E2)
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The realisation of a gluing -/

section Glu

/-- `F ↦ F ∘ j`. -/
def p1byDj {m : ℕ} {X : NodalSurface m} (F : Form E2 X) : Form E2 X := fun y => (F y).comp (X.j.J y)

/-- `F ↦ J F` along the map `w`. -/
def p1byJv {m : ℕ} {X : NodalSurface m} (w : X.S → S2) (F : Form E2 X) : Form E2 X := fun y =>
  (jStd.J (w y)).comp (F y)

variable (C : NTChart chain3 ntCentre3)

/-- **A gluing of the forms on the chain along `G`.** -/
structure P1byGl (a : Fin chain3.k → ℂ) {m : ℕ} (X : NodalSurface m) (G : X.S → S2)
    (s : (ntFib C) 0) where
  H : Form E2 chain3.X → Form E2 X
  B : Form E2 X → Form E2 chain3.X
  HB : ∀ h, H (B h) = h
  BH : ∀ F, B (H F) = F - p1byTau a F
  HJ : ∀ F, H (p1byJv ntCentre3.fold F) = p1byJv G (H F)
  Hj : ∀ F, H (p1byDj F) = p1byDj (H F)
  Hn : ∀ F, H (-F) = -H F
  sec : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
    (B (X.dbar jStd G)) s.1

variable {C}

/-- `ζ ↦ (dN)⁻¹ ζ`, from the forms along `N ∘ G` to the forms along `G`. -/
def p1byDi {m : ℕ} {X : NodalSurface m} (N : HolAutS2) (G : X.S → S2) (ζ : Form E2 X) :
    Form E2 X := fun y => (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.ψ (N.φ (G y)) : E2 →L[ℝ] E2).comp (ζ y)

lemma p1by_Di_d {m : ℕ} {X : NodalSurface m} (N : HolAutS2) (G : X.S → S2) (h : Form E2 X) :
    p1byDi N G (fun y => (N.d (G y)).comp (h y)) = h :=
  funext fun y => ContinuousLinearMap.ext fun v => N.dψ_d (G y) (h y v)

/-- `(dN)⁻¹ J = J (dN)⁻¹`. -/
lemma p1by_Di_J (N : HolAutS2) (q : S2) (v : E2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.ψ (N.φ q) : E2 →L[ℝ] E2) (jStd.J (N.φ q) v) =
      jStd.J q ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.ψ (N.φ q) : E2 →L[ℝ] E2) v) := by
  have h1 : ∀ w, N.d q ((mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.ψ (N.φ q) : E2 →L[ℝ] E2) w) = w := fun w => by
    have h := N.d_dψ (N.φ q) w
    rwa [N.left] at h
  have h2 : ∀ w, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.ψ (N.φ q) : E2 →L[ℝ] E2) (N.d q w) = w :=
    N.dψ_d q
  set D : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.ψ (N.φ q)
  have h3 : N.d q (jStd.J q (D v)) = jStd.J (N.φ q) (N.d q (D v)) :=
    congrArg (fun L : E2 →L[ℝ] E2 => L (D v)) (p1bz10_d_J N q)
  have h4 : jStd.J (N.φ q) (N.d q (D v)) = jStd.J (N.φ q) v := congrArg _ (h1 v)
  exact (congrArg D (h3.trans h4)).symm.trans (h2 _)

/-- `H` sends anti-linear forms to anti-linear forms. -/
lemma p1by_H_anti {a : Fin chain3.k → ℂ} {m : ℕ} {X : NodalSurface m} {G : X.S → S2}
    {s : (ntFib C) 0} (Q : P1byGl C a X G s) {F : Form E2 chain3.X}
    (ha : p1byJv ntCentre3.fold F = -p1byDj F) (y : X.S) :
    (jStd.J (G y)).comp (Q.H F y) = -((Q.H F y).comp (X.j.J y)) := by
  have h := Q.HJ F
  rw [ha, Q.Hn, Q.Hj] at h
  exact (congrFun h y).symm

lemma p1by_d_anti {m : ℕ} {X : NodalSurface m} (N : HolAutS2) {G : X.S → S2} {h : Form E2 X}
    {y : X.S} (hy : (jStd.J (G y)).comp (h y) = -((h y).comp (X.j.J y))) :
    (jStd.J (N.φ (G y))).comp ((N.d (G y)).comp (h y)) =
      -(((N.d (G y)).comp (h y)).comp (X.j.J y)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have e1 := congrArg (fun L : E2 →L[ℝ] E2 => L (h y v)) (p1bz10_d_J N (G y))
  have e2 := congrArg (fun L : E2 →L[ℝ] E2 => N.d (G y) (L v)) hy
  exact e1.symm.trans (e2.trans (map_neg (N.d (G y)) _))

lemma p1by_Di_anti {m : ℕ} {X : NodalSurface m} (N : HolAutS2) {G : X.S → S2} {ζ : Form E2 X}
    (h : ∀ y, (jStd.J (N.φ (G y))).comp (ζ y) = -((ζ y).comp (X.j.J y))) :
    -p1byJv G (p1byDi N G ζ) = p1byDi N G (p1byDj ζ) := by
  refine funext fun y => ContinuousLinearMap.ext fun w => ?_
  set D : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.ψ (N.φ (G y)) with hD
  have e1 : D (jStd.J (N.φ (G y)) (ζ y w)) = jStd.J (G y) (D (ζ y w)) :=
    p1by_Di_J N (G y) (ζ y w)
  have e2 : D (jStd.J (N.φ (G y)) (ζ y w)) = -D (ζ y (X.j.J y w)) :=
    (congrArg (fun L : E2 →L[ℝ] E2 => D (L w)) (h y)).trans (map_neg D _)
  change -(jStd.J (G y) (D (ζ y w))) = D (ζ y (X.j.J y w))
  rw [← e1, e2, neg_neg]

/-- A vector of the fibre is represented by a form anti-linear at every point. -/
lemma p1by_ex_form (v : (ntFib C) 0) : ∃ F : Form E2 chain3.X,
    p1byJv ntCentre3.fold F = -p1byDj F ∧
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) F v.1 := by
  classical
  obtain ⟨F, hF, hr⟩ := p1bz9_ex_form v.2
  refine ⟨fun y => if ∀ q ∈ chain3.X.nodes, y ∉ q then F y else 0, ?_,
    p1bz10_congr (fun y hy => (if_pos hy).symm) hr⟩
  funext y
  change (jStd.J (ntCentre3.fold y)).comp (if ∀ q ∈ chain3.X.nodes, y ∉ q then F y else 0) =
    -((if ∀ q ∈ chain3.X.nodes, y ∉ q then F y else 0).comp (chain3.X.j.J y))
  by_cases hy : ∀ q ∈ chain3.X.nodes, y ∉ q
  · rw [if_pos hy]; exact hF y hy
  · rw [if_neg hy, ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, neg_zero]

/-- `B H F` represents `w` when `F` does and `ρ_a w = w`. -/
lemma p1by_BH_rep {a : Fin chain3.k → ℂ} {m : ℕ} {X : NodalSurface m} {G : X.S → S2}
    {s : (ntFib C) 0} (h1 : ∀ o, C.A.s0 o = 1) (hs : ‖a‖ < ntSpA1 C) (hh : ∀ j, ‖a j‖ < 1 / 2)
    (Q : P1byGl C a X G s) {w : (ntFib C) 0} (hw : p1b3Rho C a 0 w = w) {F : Form E2 chain3.X}
    (hr : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) F w.1) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) (Q.B (Q.H F)) w.1 := by
  rw [Q.BH]
  have h := p1by_rho_rep C h1 hs hh hr
  rwa [hw] at h

/-- The form of `J w`. -/
lemma p1by_cx_rep {a : Fin chain3.k → ℂ} {m : ℕ} {X : NodalSurface m} {G : X.S → S2}
    {s : (ntFib C) 0} (h1 : ∀ o, C.A.s0 o = 1) (hs : ‖a‖ < ntSpA1 C) (hh : ∀ j, ‖a j‖ < 1 / 2)
    (Q : P1byGl C a X G s) (N : HolAutS2) {w w' : (ntFib C) 0} (hw' : w' = p1bz9JC C 0 w)
    (hw : p1b3Rho C a 0 w' = w') {ζ : Form E2 X}
    (ha : ∀ y, (jStd.J (N.φ (G y))).comp (ζ y) = -((ζ y).comp (X.j.J y)))
    (hr : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (Q.B (p1byDi N G ζ)) w.1) :
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (Q.B (p1byDi N G (p1byDj ζ))) w'.1 := by
  set F₁ : Form E2 chain3.X := Q.B (p1byDi N G ζ) with hF₁
  have hr' : IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (-p1byJv ntCentre3.fold F₁) w'.1 := by
    rw [hw']
    exact p1bz9_isFormRep hr
  have h := p1by_BH_rep h1 hs hh Q hw hr'
  rwa [Q.Hn, Q.HJ, hF₁, Q.HB, p1by_Di_anti N ha] at h

/-- **The realisation given by a gluing**, for a fibre `L` read as `{w | ρ_a w = w}` by `rd`. -/
def p1byGlu {a : Fin chain3.k → ℂ} {m : ℕ} {X : NodalSurface m} {G : X.S → S2}
    (h1 : ∀ o, C.A.s0 o = 1) (hs : ‖a‖ < ntSpA1 C) (hh : ∀ j, ‖a j‖ < 1 / 2) {L : Type 1} {g₀ : L}
    {J : L → L} (rd : L → (ntFib C) 0) (hinj : Injective rd)
    (hfix : ∀ v, p1b3Rho C a 0 (rd v) = rd v) (hrJ : ∀ v, rd (J v) = p1bz9JC C 0 (rd v))
    (Q : P1byGl C a X G (rd g₀)) (N : HolAutS2) : P1Bz10At L g₀ J X (N.φ ∘ G) where
  Rep v ζ := (∀ y : X.S, (jStd.J (N.φ (G y))).comp (ζ y) = -((ζ y).comp (X.j.J y))) ∧
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (Q.B (p1byDi N G ζ)) (rd v).1
  ex v := by
    obtain ⟨F, hF, hr⟩ := p1by_ex_form (rd v)
    refine ⟨fun y => (N.d (G y)).comp (Q.H F y), fun y => p1by_d_anti N (p1by_H_anti Q hF y), ?_⟩
    rw [p1by_Di_d]
    exact p1by_BH_rep h1 hs hh Q (hfix v) hr
  uniq v w ζ hv hw := hinj (Subtype.ext (hv.2.unique hw.2))
  sec := by
    refine ⟨fun y => ContinuousLinearMap.ext
      ((NodalSurface.mem_antiLinearForms ..).1 (X.dbar_mem_antiLinearForms jStd (N.φ ∘ G) y)), ?_⟩
    have e : X.dbar jStd (N.φ ∘ G) = fun y => (N.d (G y)).comp (X.dbar jStd G y) :=
      funext fun y => p1bz10_dbar_aut X N G y
    rw [e, p1by_Di_d]
    exact Q.sec
  cx v ζ hv := by
    refine ⟨fun y => ?_, p1by_cx_rep h1 hs hh Q N (hrJ v) (hfix _) hv.1 hv.2⟩
    have h : (jStd.J (N.φ (G y))).comp (ζ y) = -((ζ y).comp (X.j.J y)) := hv.1 y
    rw [← ContinuousLinearMap.comp_assoc, h, ContinuousLinearMap.neg_comp]

end Glu

/-! ## 2. The transports along the nodal map -/

section Frames

variable (η : Section E2 chain3.X)

/-- `u = exp_c(η)`. -/
abbrev p1byU : chain3.X.S → S2 := ntExp ntCentre3 p1NLoc η

/-- **The transport `Γ(u(y), c(y))`.** -/
def p1byLg (y : chain3.X.S) : E2 →L[ℝ] E2 := p1NLoc.transport jStd (ntCentre3.fold y) (η y)

/-- Its inverse. -/
def p1byLi (y : chain3.X.S) : E2 →L[ℝ] E2 := Ring.inverse (p1byLg η y)

variable {η} (hη : ∀ y, IsUnit (p1byLg η y))

include hη in
lemma p1byLg_Li (y : chain3.X.S) :
    (p1byLg η y).comp (p1byLi η y) = ContinuousLinearMap.id ℝ E2 :=
  Ring.mul_inverse_cancel _ (hη y)

include hη in
lemma p1byLi_Lg (y : chain3.X.S) :
    (p1byLi η y).comp (p1byLg η y) = ContinuousLinearMap.id ℝ E2 :=
  Ring.inverse_mul_cancel _ (hη y)

variable (η)

lemma p1byLg_J (y : chain3.X.S) : (p1byLg η y).comp (jStd.J (ntCentre3.fold y)) =
    (jStd.J (p1byU η y)).comp (p1byLg η y) := p1NLoc.transport_comp_J jStd _ _

/-- The section of the nodal chart. -/
lemma p1by_secF (y : chain3.X.S) : ntSecF ntCentre3 p1NLoc η y =
    (p1byLi η y).comp (chain3.X.dbar jStd (p1byU η) y) := rfl

lemma p1by_ht_pt2 : (1 / 2 : ℝ) ≤ p1nsHt (pt 2) := by
  rw [p1nsHt_eq]; simp [pt]; norm_num

lemma p1by_src_pt2 : (pt 2 : S2) ∈ (φp).source := mem_extChartAt_source _

/-- The local addition is the addition of the chart at `e₂` on the ghosts. -/
lemma p1by_add_ghost (v : E2) : NTChartAdd p1NLoc (pt 2) v :=
  ⟨p1by_src_pt2, p1NLoc_chart p1by_src_pt2 (p1ns_cen_eq p1by_ht_pt2) v⟩

lemma p1by_tcc_self (w : E2) :
    tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (pt 2 : S2) (pt 2 : S2) w = w :=
  tangentCoordChange_self (I := 𝓘(ℝ, E2)) (mem_extChartAt_source _)

/-- **On the ghosts the inverse transport is the change of charts from `u(y)` to `e₂`.** -/
lemma p1by_Li_ghost {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (z : S2) :
    p1byLi η (NTSph.comp chain3.k v z) = tangentCoordChange 𝓘(ℝ, E2)
      (p1cgCmp (p1byU η) v z) (pt 2 : S2) (p1cgCmp (p1byU η) v z) := by
  have hf := p1ci_fold_ghost hv z
  have e : p1cgCmp (p1byU η) v z = p1NLoc.ex ⟨pt 2, η (NTSph.comp chain3.k v z)⟩ :=
    p1cg_cmp_ghost p1NLoc η hv z
  rw [e]
  have h : p1byLi η (NTSph.comp chain3.k v z) =
      Ring.inverse (p1NLoc.transport jStd (pt 2) (η (NTSph.comp chain3.k v z))) := by
    rw [p1byLi, p1byLg, hf]
  rw [h, nt_transport_inv (Eventually.of_forall fun v => p1by_add_ghost v)]
  exact ContinuousLinearMap.ext fun w => p1by_tcc_self _

/-- The ghosts have values in the chart at `e₂`. -/
lemma p1by_src_ghost {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (z : S2) :
    p1cgCmp (p1byU η) v z ∈ (φp).source := by
  rw [show p1cgCmp (p1byU η) v z = p1NLoc.ex ⟨pt 2, η (NTSph.comp chain3.k v z)⟩ from
    p1cg_cmp_ghost p1NLoc η hv z, (p1by_add_ghost _).2]
  exact s2_symm_mem_source _ _

/-- **On the ghosts the transport is the change of charts from `e₂` to `u(y)`.** -/
lemma p1by_Lg_ghost {v : Fin (chain3.k + 1)} (hv : v ≠ 0) (z : S2) :
    p1byLg η (NTSph.comp chain3.k v z) = tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2)
      (p1cgCmp (p1byU η) v z) (p1cgCmp (p1byU η) v z) := by
  have hf := p1ci_fold_ghost hv z
  have e : p1cgCmp (p1byU η) v z = p1NLoc.ex ⟨pt 2, η (NTSph.comp chain3.k v z)⟩ :=
    p1cg_cmp_ghost p1NLoc η hv z
  rw [e]
  have h : p1byLg η (NTSph.comp chain3.k v z) =
      p1NLoc.transport jStd (pt 2) (η (NTSph.comp chain3.k v z)) := by
    rw [p1byLg, hf]
  rw [h, nt_transport_chart (Eventually.of_forall fun v => p1by_add_ghost v)]
  exact ContinuousLinearMap.ext fun w => congrArg _ (p1by_tcc_self w)

/-- The local addition is the addition of the chart at `e₂` on the main sphere at height
`≥ 1/2`. -/
lemma p1by_add_main {z : S2} (hz : 1 / 2 ≤ p1nsHt z) (v : E2) : NTChartAdd p1NLoc z v :=
  ⟨p1bu1_source hz, p1NLoc_chart (p1bu1_source hz) (p1ns_cen_eq hz) v⟩

lemma p1by_src_main {z : S2} (hz : 1 / 2 ≤ p1nsHt z) : p1cgCmp (p1byU η) 0 z ∈ (φp).source := by
  rw [show p1cgCmp (p1byU η) 0 z = _ from p1cg_cmp_main p1NLoc η z, (p1by_add_main hz _).2]
  exact s2_symm_mem_source _ _

/-- At height `≥ 1/2` on the main sphere the transport, read at `e₂`, is the change of charts from
`z` to `e₂`. -/
lemma p1by_Lg_main {z : S2} (hz : 1 / 2 ≤ p1nsHt z) :
    (tangentCoordChange 𝓘(ℝ, E2) (p1cgCmp (p1byU η) 0 z) (pt 2 : S2)
      (p1cgCmp (p1byU η) 0 z)).comp (p1byLg η (NTSph.comp chain3.k 0 z)) =
      tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) z := by
  have hs := p1by_src_main η hz
  have e : p1cgCmp (p1byU η) 0 z = p1NLoc.ex ⟨z, η (NTSph.comp chain3.k 0 z)⟩ :=
    p1cg_cmp_main p1NLoc η z
  have h : p1byLg η (NTSph.comp chain3.k 0 z) =
      p1NLoc.transport jStd z (η (NTSph.comp chain3.k 0 z)) := by
    rw [p1byLg, p1ci_fold_main]
  rw [h, nt_transport_chart (Eventually.of_forall fun v => p1by_add_main hz v), ← e]
  exact ContinuousLinearMap.ext fun w => s2_tcc_inv' _ _ hs _

variable {η}

include hη in
/-- **The frames at the node `A ∼ B`**: the transports on `A`. -/
theorem p1byFr0 : P1byFr (p1cgW1 (p1byU η)) (fun z => p1byLg η (NTSph.comp chain3.k 0 z))
    (fun z => p1byLi η (NTSph.comp chain3.k 0 z)) where
  l _ := p1byLg_Li hη _
  r _ := p1byLi_Lg hη _
  src _ hz := p1by_src_main η hz

include hη in
/-- **The frames at the node `B ∼ C`**: the transports on `B`, turned by `r`. -/
theorem p1byFr1 : P1byFr (p1cgW2 (p1byU η))
    (fun z => p1byLg η (NTSph.comp chain3.k 1 (rotS ntFlip z)))
    (fun z => p1byLi η (NTSph.comp chain3.k 1 (rotS ntFlip z))) where
  l _ := p1byLg_Li hη _
  r _ := p1byLi_Lg hη _
  src _ _ := p1by_src_ghost η (by decide) _

end Frames

/-! ## 3. `U (1 - π̂_a) Q` at the two nodes -/

section UTQ

/-- `(1 - π̂_a)` depends only on `ν₁` and on `ν₂` at height `> 43/50`. -/
lemma p1by_theta_congr {a : ℂ} (ha : a ∈ t4kΛ) {ν ν' : Form E2 twoSpheres}
    (h1 : ∀ z : S2, ν (Sum.inl z) = ν' (Sum.inl z))
    (h2 : ∀ w : S2, 43 / 50 < p1nsHt w → ν (Sum.inr w) = ν' (Sum.inr w)) :
    zyTheta a ν = zyTheta a ν' :=
  p1bz11_theta_congr ha h1 fun w hw => h2 w (by
    by_contra hc
    exact hw (p1bz11_far_ht ha (not_lt.1 hc)).2)

/-- **`U (1 - π̂_a) ν`**, for the cut-offs of the node chart. -/
lemma p1by_U_theta {a : ℂ} (ha : a ∈ t4kΛ) (T : P1Bu1Tr E2 a) (h3 : T.χ₃ = p1bu1Chi3)
    (ν μ : Form E2 twoSpheres)
    (hl : ∀ z : S2, 43 / 50 < p1nsHt z → μ (Sum.inl z) = (T.Γi z).comp (zyTheta a ν (Sum.inl z)))
    (hl0 : ∀ z : S2, p1nsHt z ≤ 43 / 50 → μ (Sum.inl z) = 0)
    (hr : ∀ w : S2, μ (Sum.inr w) = zyTheta a ν (Sum.inr w)) : T.U (zyTheta a ν) = μ := by
  funext x
  rcases x with z | w
  · change T.χ₃ z • (T.Γi z).comp (zyTheta a ν (Sum.inl z)) = μ (Sum.inl z)
    by_cases hz : p1nsHt z ≤ 43 / 50
    · rw [hl0 z hz, p1bz11_theta_inl_zero ν (p1bz11_far_ht ha hz).1]; simp
    · have hc : p1bu1Chi3 z = 1 := by
        rw [p1bu1Chi3]; exact p1nsCut_eq_one (by norm_num) (by linarith)
      rw [hl z (not_le.1 hz), h3, hc, one_smul]
  · exact (hr w).symm

/-- The cut-offs of the two nodes on the components of the chain. -/
lemma p1by_cut_cutS (lo hi : ℝ) (z : S2) : ntCutS lo hi true z = p1nsCut lo hi z := by
  rw [ntCutS, p1nsCut, p1nsHt_eq, ntHt_true]

lemma p1by_cut_flip (lo hi : ℝ) (z : S2) :
    ntCutS lo hi false (rotS ntFlip z) = p1nsCut lo hi z := by
  have e : ntHt false (rotS ntFlip z) = p1nsHt z := by
    rw [p1nsHt_eq]
    change -((rotS ntFlip z : S2) : E3) 2 = _
    simp [ntFlip_apply]
  rw [ntCutS, p1nsCut, e]

lemma p1by_cut0 (lo hi : ℝ) (z : S2) :
    ntNodeCut chain3 lo hi p1ccrMG (NTSph.comp chain3.k 0 z) = p1nsCut lo hi z ∧
      ntNodeCut chain3 lo hi p1ccrMG (NTSph.comp chain3.k 1 z) = p1nsCut lo hi z := by
  have h0 : ntCut chain3 lo hi (chain3.ends p1ccrMG).1 (NTSph.comp chain3.k 0 z) =
      ntCutS lo hi true z := if_pos rfl
  have h1 : ntCut chain3 lo hi (chain3.ends p1ccrMG).2 (NTSph.comp chain3.k 0 z) = 0 :=
    if_neg (show ¬ ((0 : Fin 3) = 1) by decide)
  have h2 : ntCut chain3 lo hi (chain3.ends p1ccrMG).1 (NTSph.comp chain3.k 1 z) = 0 :=
    if_neg (show ¬ ((1 : Fin 3) = 0) by decide)
  have h3 : ntCut chain3 lo hi (chain3.ends p1ccrMG).2 (NTSph.comp chain3.k 1 z) =
      ntCutS lo hi true z := if_pos rfl
  exact ⟨((congrArg₂ (· + ·) h0 h1).trans (add_zero _)).trans (p1by_cut_cutS lo hi z),
    ((congrArg₂ (· + ·) h2 h3).trans (zero_add _)).trans (p1by_cut_cutS lo hi z)⟩

lemma p1by_cut1 (lo hi : ℝ) (z : S2) :
    ntNodeCut chain3 lo hi p1ccrGG (NTSph.comp chain3.k 1 (rotS ntFlip z)) = p1nsCut lo hi z ∧
      ntNodeCut chain3 lo hi p1ccrGG (NTSph.comp chain3.k 2 z) = p1nsCut lo hi z := by
  have h0 : ntCut chain3 lo hi (chain3.ends p1ccrGG).1
      (NTSph.comp chain3.k 1 (rotS ntFlip z)) = ntCutS lo hi false (rotS ntFlip z) := if_pos rfl
  have h1 : ntCut chain3 lo hi (chain3.ends p1ccrGG).2
      (NTSph.comp chain3.k 1 (rotS ntFlip z)) = 0 :=
    if_neg (show ¬ ((1 : Fin 3) = 2) by decide)
  have h2 : ntCut chain3 lo hi (chain3.ends p1ccrGG).1 (NTSph.comp chain3.k 2 z) = 0 :=
    if_neg (show ¬ ((2 : Fin 3) = 1) by decide)
  have h3 : ntCut chain3 lo hi (chain3.ends p1ccrGG).2 (NTSph.comp chain3.k 2 z) =
      ntCutS lo hi true z := if_pos rfl
  exact ⟨((congrArg₂ (· + ·) h0 h1).trans (add_zero _)).trans (p1by_cut_flip lo hi z),
    ((congrArg₂ (· + ·) h2 h3).trans (zero_add _)).trans (p1by_cut_cutS lo hi z)⟩

/-- The components of `χ Γ⁻¹ F` and `χ Γ F`. -/
lemma p1by_down_0 (χ : chain3.X.S → ℝ) (F : Form E2 chain3.X) (z : S2) :
    ntDownF ntCentre3 χ F (NTSph.comp chain3.k 0 z) = χ (NTSph.comp chain3.k 0 z) •
      (tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) z).comp (F (NTSph.comp chain3.k 0 z)) := by
  rw [ntDownF, p1ci_fold_main]

lemma p1by_down_ghost (χ : chain3.X.S → ℝ) (F : Form E2 chain3.X) {v : Fin (chain3.k + 1)}
    (hv : v ≠ 0) (z : S2) : ntDownF ntCentre3 χ F (NTSph.comp chain3.k v z) =
      χ (NTSph.comp chain3.k v z) • F (NTSph.comp chain3.k v z) := by
  rw [ntDownF, p1ci_fold_ghost hv]
  congr 1
  exact ContinuousLinearMap.ext fun w => p1by_tcc_self _

lemma p1by_up_0 (χ : chain3.X.S → ℝ) (F : Form E2 chain3.X) (z : S2) :
    ntUpF ntCentre3 χ F (NTSph.comp chain3.k 0 z) = χ (NTSph.comp chain3.k 0 z) •
      (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) z z).comp (F (NTSph.comp chain3.k 0 z)) := by
  have e : ntGam ntCentre3 (NTSph.comp chain3.k 0 z) =
      tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) z z := by
    change tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) (ntCentre3.fold (NTSph.comp chain3.k 0 z))
      (ntCentre3.fold (NTSph.comp chain3.k 0 z)) = _
    rw [p1ci_fold_main]
  rw [ntUpF, e]

lemma p1by_up_ghost (χ : chain3.X.S → ℝ) (F : Form E2 chain3.X) {v : Fin (chain3.k + 1)}
    (hv : v ≠ 0) (z : S2) : ntUpF ntCentre3 χ F (NTSph.comp chain3.k v z) =
      χ (NTSph.comp chain3.k v z) • F (NTSph.comp chain3.k v z) := by
  rw [ntUpF]
  congr 1
  exact ContinuousLinearMap.ext fun w => ntGam_of_eq ntCentre3 (p1ci_fold_ghost hv z) _

variable {η : Section E2 chain3.X} (hη : ∀ y, IsUnit (p1byLg η y)) {a : ℂ} (ha : a ∈ t4kΛ)

/-- **`U (1 - π̂_a) Q` at the node `A ∼ B`** is the reading of `τ_a` there. -/
theorem p1by_UTQ0 (F : Form E2 chain3.X) :
    (p1byTr ha (p1byFr0 hη)).U (zyTheta a ((p1byTr ha (p1byFr0 hη)).Q (p1byPull0 F))) =
      p1byPull0 (p1byTau0 a F) := by
  set T := p1byTr ha (p1byFr0 hη) with hT
  have hΓ : ∀ z : S2, 1 / 2 ≤ p1nsHt z → T.Γ z = tangentCoordChange 𝓘(ℝ, E2) z (pt 2 : S2) z :=
    fun z hz => p1by_Lg_main η hz
  have hΓi : ∀ z : S2, 43 / 50 < p1nsHt z →
      T.Γi z = tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) z z := fun z hz => by
    have hz2 : 1 / 2 ≤ p1nsHt z := by linarith
    have hc : T.χ z ≠ 0 := by
      change p1bu1Chi z ≠ 0
      rw [p1bu1Chi, p1nsCut_eq_one (by norm_num) hz.le]; exact one_ne_zero
    refine ContinuousLinearMap.ext fun w => ?_
    have e1 := congrArg (fun L : E2 →L[ℝ] E2 =>
      L (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) z z w)) (T.hΓ' z hc)
    rw [hΓ z hz2] at e1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at e1
    rwa [s2_tcc_inv' _ _ (p1bu1_source hz2)] at e1
  have e : zyTheta a (T.Q (p1byPull0 F)) = zyTheta a (p1byPull0
      (ntDownF ntCentre3 (ntNChi4 chain3 p1ccrMG) F)) := by
    refine p1by_theta_congr ha (fun z => ?_) fun w hw => ?_
    · change p1bu1Chi z • (T.Γ z).comp (F (NTSph.comp chain3.k 0 z)) =
        ntDownF ntCentre3 (ntNChi4 chain3 p1ccrMG) F (NTSph.comp chain3.k 0 z)
      rw [p1by_down_0, ntNChi4, (p1by_cut0 _ _ z).1]
      by_cases hc : p1bu1Chi z = 0
      · have hc' : p1nsCut (21 / 25) (43 / 50) z = 0 := hc
        rw [hc, hc', zero_smul, zero_smul]
      · rw [hΓ z (by linarith [p1bu1Chi_ht hc])]
    · change F (NTSph.comp chain3.k 1 w) =
        ntDownF ntCentre3 (ntNChi4 chain3 p1ccrMG) F (NTSph.comp chain3.k 1 w)
      rw [p1by_down_ghost _ _ (by decide), ntNChi4, (p1by_cut0 _ _ w).2,
        p1nsCut_eq_one (by norm_num) hw.le, one_smul]
  rw [e]
  refine p1by_U_theta ha T rfl _ _ (fun z hz => ?_) (fun z hz => ?_) fun w => ?_
  · change ntUpF ntCentre3 _ _ (NTSph.comp chain3.k 0 z) = _
    rw [p1by_up_0, ntNChi3, (p1by_cut0 _ _ z).1, p1nsCut_eq_one (by norm_num) (by linarith),
      one_smul, hΓi z hz]
    rfl
  · change ntUpF ntCentre3 _ _ (NTSph.comp chain3.k 0 z) = _
    rw [p1by_up_0]
    change _ • (tangentCoordChange 𝓘(ℝ, E2) (pt 2 : S2) z z).comp (zyTheta a _ (Sum.inl z)) = 0
    rw [p1bz11_theta_inl_zero _ (p1bz11_far_ht ha hz).1]; simp
  · change ntUpF ntCentre3 _ _ (NTSph.comp chain3.k 1 w) = _
    rw [p1by_up_ghost _ _ (by decide), ntNChi3, (p1by_cut0 _ _ w).2]
    change _ • zyTheta a _ (Sum.inr w) = _
    by_cases hw : p1nsHt w ≤ 43 / 50
    · rw [p1bz11_theta_inr_zero _ (p1bz11_far_ht ha hw).2, smul_zero]
    · rw [p1nsCut_eq_one (by norm_num) (by linarith), one_smul]

/-- `(1 - π̂_a) ν` for `ν = pull₁ (χ₄ Γ⁻¹ F)`, brought back by `χ₃ Γ` and read at the node
`B ∼ C`. -/
lemma p1by_pull1_tau1 (F : Form E2 chain3.X) : p1byPull1 (p1byTau1 a F) = p1byTwo
    (fun z => p1nsCut (19 / 25) (39 / 50) z • zyTheta a (p1byPull1
      (ntDownF ntCentre3 (ntNChi4 chain3 p1ccrGG) F)) (Sum.inl z))
    (fun z => p1nsCut (19 / 25) (39 / 50) z • zyTheta a (p1byPull1
      (ntDownF ntCentre3 (ntNChi4 chain3 p1ccrGG) F)) (Sum.inr z)) := by
  set μ := zyTheta a (p1byPull1 (ntDownF ntCentre3 (ntNChi4 chain3 p1ccrGG) F))
  funext x
  rcases x with z | w
  · change (ntUpF ntCentre3 _ (p1byPush1 μ) (NTSph.comp chain3.k 1 (gwIso_R z))).comp _ = _
    rw [p1by_up_ghost _ _ (by decide), ntNChi3, p1cg_R_eq_flip, (p1by_cut1 _ _ z).1]
    refine ContinuousLinearMap.ext fun v => ?_
    change p1nsCut (19 / 25) (39 / 50) z • (p1byRot (p1byL μ)) (rotS ntFlip z)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) gwIso_R z v) = _
    rw [← p1cg_R_eq_flip]
    exact congrArg (fun L : E2 →L[ℝ] E2 => p1nsCut (19 / 25) (39 / 50) z • L v)
      (congrFun (p1byRot_rot (p1byL μ)) z)
  · change ntUpF ntCentre3 _ (p1byPush1 μ) (NTSph.comp chain3.k 2 w) = _
    rw [p1by_up_ghost _ _ (by decide), ntNChi3, (p1by_cut1 _ _ w).2]
    rfl

/-- The first component of `pull₁ (χ₄ Γ⁻¹ F)`. -/
lemma p1by_pull1_down (F : Form E2 chain3.X) (z : S2) :
    p1byPull1 (ntDownF ntCentre3 (ntNChi4 chain3 p1ccrGG) F) (Sum.inl z) =
      p1bu1Chi z • p1byPull1 F (Sum.inl z) := by
  change (ntDownF ntCentre3 _ F (NTSph.comp chain3.k 1 (gwIso_R z))).comp _ = _
  rw [p1by_down_ghost _ _ (by decide), ntNChi4, p1cg_R_eq_flip, (p1by_cut1 _ _ z).1,
    ← p1cg_R_eq_flip]
  rfl

/-- The second component of `pull₁ (χ₄ Γ⁻¹ F)` at height `> 43/50`. -/
lemma p1by_pull1_down' (F : Form E2 chain3.X) {w : S2} (hw : 43 / 50 < p1nsHt w) :
    p1byPull1 (ntDownF ntCentre3 (ntNChi4 chain3 p1ccrGG) F) (Sum.inr w) =
      p1byPull1 F (Sum.inr w) := by
  change ntDownF ntCentre3 _ F (NTSph.comp chain3.k 2 w) = _
  rw [p1by_down_ghost _ _ (by decide), ntNChi4, (p1by_cut1 _ _ w).2,
    p1nsCut_eq_one (by norm_num) hw.le, one_smul]
  rfl

include ha in
/-- **`U (1 - π̂_a) ν` at the node `B ∼ C`** is the reading of `τ_a` there, for transports which
are the identity near the node after the reading. -/
theorem p1by_UTQ1_gen (T : P1Bu1Tr E2 a) (h3 : T.χ₃ = p1bu1Chi3) (F : Form E2 chain3.X)
    (ν μ : Form E2 twoSpheres)
    (hν1 : ∀ z : S2, ν (Sum.inl z) = p1bu1Chi z • p1byPull1 F (Sum.inl z))
    (hν2 : ∀ w : S2, 43 / 50 < p1nsHt w → ν (Sum.inr w) = p1byPull1 F (Sum.inr w))
    (hμ1 : ∀ z : S2, 43 / 50 < p1nsHt z →
      μ (Sum.inl z) = (T.Γi z).comp (p1byPull1 (p1byTau1 a F) (Sum.inl z)))
    (hμ0 : ∀ z : S2, p1nsHt z ≤ 43 / 50 → μ (Sum.inl z) = 0)
    (hμ2 : ∀ w : S2, μ (Sum.inr w) = p1byPull1 (p1byTau1 a F) (Sum.inr w)) :
    T.U (zyTheta a ν) = μ := by
  have e : zyTheta a ν = zyTheta a (p1byPull1 (ntDownF ntCentre3 (ntNChi4 chain3 p1ccrGG) F)) :=
    p1by_theta_congr ha (fun z => (hν1 z).trans (p1by_pull1_down F z).symm)
      fun w hw => (hν2 w hw).trans (p1by_pull1_down' F hw).symm
  rw [e]
  refine p1by_U_theta ha T h3 _ _ (fun z hz => ?_) hμ0 fun w => ?_
  · rw [hμ1 z hz, p1by_pull1_tau1]
    change (T.Γi z).comp (p1nsCut (19 / 25) (39 / 50) z • _) = _
    rw [p1nsCut_eq_one (by norm_num) (by linarith), one_smul]
  · rw [hμ2, p1by_pull1_tau1]
    change p1nsCut (19 / 25) (39 / 50) w • _ = _
    by_cases hw : p1nsHt w ≤ 43 / 50
    · rw [p1bz11_theta_inr_zero _ (p1bz11_far_ht ha hw).2, smul_zero]
    · rw [p1nsCut_eq_one (by norm_num) (by linarith), one_smul]

/-- `pull₁ (τ_a F)` vanishes on the first sphere at height `≤ 43/50`. -/
lemma p1by_pull1_tau1_zero (F : Form E2 chain3.X) {z : S2} (hz : zyB a z = 1) :
    p1byPull1 (p1byTau1 a F) (Sum.inl z) = 0 := by
  rw [p1by_pull1_tau1]
  change _ • zyTheta a _ (Sum.inl z) = 0
  rw [p1bz11_theta_inl_zero _ hz, smul_zero]

/-- **`U (1 - π̂_a) Q` at the node `B ∼ C`** is the reading of `τ_a` there. -/
theorem p1by_UTQ1 (F : Form E2 chain3.X) :
    (p1byTr ha (p1byFr1 hη)).U (zyTheta a ((p1byTr ha (p1byFr1 hη)).Q (p1byPull1 F))) =
      p1byPull1 (p1byTau1 a F) := by
  have hg : ∀ z : S2, (tangentCoordChange 𝓘(ℝ, E2) (p1cgCmp (p1byU η) 1 z) (pt 2 : S2)
      (p1cgCmp (p1byU η) 1 z)).comp (p1byLg η (NTSph.comp chain3.k 1 z)) =
        ContinuousLinearMap.id ℝ E2 := fun z => by
    rw [← p1by_Li_ghost η (by decide)]; exact p1byLi_Lg hη _
  have hg' : ∀ z : S2, (p1byLi η (NTSph.comp chain3.k 1 z)).comp (tangentCoordChange 𝓘(ℝ, E2)
      (pt 2 : S2) (p1cgCmp (p1byU η) 1 z) (p1cgCmp (p1byU η) 1 z)) =
        ContinuousLinearMap.id ℝ E2 := fun z => by
    rw [← p1by_Lg_ghost η (by decide)]; exact p1byLi_Lg hη _
  refine p1by_UTQ1_gen ha _ rfl F _ _ (fun z => ?_) (fun w _ => rfl) (fun z _ => ?_)
    (fun z hz => p1by_pull1_tau1_zero F (p1bz11_far_ht ha hz).1) fun w => rfl
  · refine congrArg (fun L => p1bu1Chi z • L) ?_
    exact (congrArg (fun L : E2 →L[ℝ] E2 => L.comp (p1byPull1 F (Sum.inl z)))
      (hg (rotS ntFlip z))).trans (ContinuousLinearMap.id_comp _)
  · exact ((congrArg (fun L : E2 →L[ℝ] E2 => L.comp (p1byPull1 (p1byTau1 a F) (Sum.inl z)))
      (hg' (rotS ntFlip z))).trans (ContinuousLinearMap.id_comp _)).symm

end UTQ

end GWMemoir
