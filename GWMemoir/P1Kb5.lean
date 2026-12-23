import GWMemoir.P1Kb4
import GWMemoir.P1Ka4
import GWMemoir.P1Hu4

/-!
# The forms represented by the fibres of a chart at a twisted triple point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing) and
Lemma 3.17, for the realisation `GWMemoir.p1hyAt` of the fibres over the chart `p1hgUnif`, whose
objects carry the three marked points on the ghost sphere.

A vector `w` of the fibre represents a form `ζ` on the object over `(κ, a, η)` when `ζ`, read on the
normal form of the object, is `dM_A ∘ (Γ F)` for `a = 0` and `dM_{C_a} ∘ (Γ F)_a` for `a ≠ 0`, with
a pair `F` of forms at the centre represented by `w`.

* `p1kbZ`, `p1kbQ`: the marked points of the normal forms;
* `P1kbOut`, `P1kbInt`: this relation, along one and along every isomorphism with the normal form;
* **`p1kb5_out`**, **`p1kb5_in`**: the two directions at the points of the chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. The marked points -/

/-- The three marked points on the ghost sphere: `χ⁻¹(λ)`, `-e₂`, `χ⁻¹(λκ)`. -/
def p1kbG (l κ : ℂ) : Fin 3 → S2 := ![nodeU_chart.symm l, -pt 2, nodeU_chart.symm (l * κ)]

/-- The marked points on the nodal sphere. -/
def p1kbZ (l κ : ℂ) (i : Fin 3) : S22 := Sum.inr (p1kbG l κ i)

/-- The marked points on the glued sphere, read on the main sphere. -/
def p1kbQ (a l κ : ℂ) (i : Fin 3) : S2 := p1ng1Inv (nodeSa_c a) (p1kbG l κ i)

lemma p1kbZ_eq (l κ : ℂ) (i : Fin 3) : p1TripMarked l κ (p1TripLab i) = p1kbZ l κ i :=
  p1TripMarked_lab i

lemma p1kbQ_eq {l κ : ℂ} (a : ℂ) (h : P1TripLam l κ) : p1ttQ a h = p1kbQ a l κ := by
  obtain ⟨h0, h1, h2⟩ := p1ttQ_eq a h
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma p1kbZ_adm {l κ : ℂ} (h : P1TripLam l κ) : P1NMarkAdm (p1kbZ l κ) := by
  have h5 := p1TripMarked_adm_lam h
  have e : p1kbZ l κ = fun i => p1TripMarked l κ (p1TripLab i) :=
    funext fun i => (p1kbZ_eq l κ i).symm
  have hi : Injective (p1kbZ l κ) := by
    rw [e]; exact h5.inj.comp p1TripLab.injective
  have hn : ∀ i, ∀ p ∈ twoSpheres.nodes, p1kbZ l κ i ∉ p := fun i p hp => by
    rw [← p1kbZ_eq]; exact h5.not_nodal _ p hp
  exact P1NMarkAdm.of_ghost_two hi hn (i := 0) (j := 1) rfl rfl (p1td_chi_symm_ne_neg l)
    (p1td_chi_symm_ne_pt2 (p1tco_lam_ne_zero h)) (p1nm_neg_pt2_ne 2)

lemma p1kbQ_inj {a l κ : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : P1TripLam l κ) :
    Injective (p1kbQ a l κ) := by
  rw [← p1kbQ_eq a h]; exact p1ttQ_injective ha0 ha h

/-! ## 2. The relation -/

section Rel

variable (C : NTChart sphTree2 ntCentre2)

set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- **A form on an object is represented by `w`**, along an isomorphism with the normal form
with the marked points `m` over `a = 0` and `Q` over `a ≠ 0`. -/
structure P1kbOut (T : P1hdTw twoSpheres) (m : Fin 3 → S22) (Q : Fin 3 → S2) (a : ℂ)
    (η : Section E2 twoSpheres) (w : (ntFib C) 0) {d : ℝ} (α : StableMap omS2 3 3 d)
    (ζ : Form E2 α.dom) : Prop where
  zero : a = 0 → ∃ (hz : P1NMarkAdm m) (F : Form E2 twoSpheres),
    IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) ∧
    repC (F : Form E2 sphTree2.X) w.1 ∧
      P1hnOut (p1NDomM _ hz) T.c (p1bxPre η) α (p1bucOm η F) ζ
  ne : a ≠ 0 → ∃ (hQ : Injective Q) (F : Form E2 twoSpheres),
    IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) ∧
    repC (F : Form E2 sphTree2.X) w.1 ∧
      P1hnOut (p1nmSph _ hQ) (p1hfC T a) (p1NGl stdCutoff a (p1bxPre η)) α
        (p1bucPf a (p1bxPre η) (p1bucOm η F)) ζ

/-- The same along every isomorphism with the normal form. -/
structure P1kbInt (T : P1hdTw twoSpheres) (m : Fin 3 → S22) (Q : Fin 3 → S2) (a : ℂ)
    (η : Section E2 twoSpheres) (w : (ntFib C) 0) {d : ℝ} (α : StableMap omS2 3 3 d)
    (ζ : Form E2 α.dom) : Prop where
  zero : a = 0 → ∃ (hz : P1NMarkAdm m) (F : Form E2 twoSpheres),
    repC (F : Form E2 sphTree2.X) w.1 ∧
      P1hnInt (p1NDomM _ hz) T.c (p1bxPre η) α (p1bucOm η F) ζ
  ne : a ≠ 0 → ∃ (hQ : Injective Q) (F : Form E2 twoSpheres),
    repC (F : Form E2 sphTree2.X) w.1 ∧
      P1hnInt (p1nmSph _ hQ) (p1hfC T a) (p1NGl stdCutoff a (p1bxPre η)) α
        (p1bucPf a (p1bxPre η) (p1bucOm η F)) ζ

end Rel

/-! ## 3. Equal objects and maps -/

section Eq

variable {L : Type 1} {g₀ : L} {J : L → L}

lemma p1kb5_mapEq {m : ℕ} {X : NodalSurface m} {u u' : X.S → S2} (h : u' = u)
    (P : P1Bz10At L g₀ J X u) (v : L) (ζ : Form E2 X) :
    (p1bz13Map h P).Rep v ζ ↔ P.Rep v ζ := by subst h; exact Iff.rfl

lemma p1kb5_setTwo {k n : ℕ} {u : S2 ⊕ S2 → S2} {u' : twoSpheres.S → S2} (h : u' = u)
    (P : P1Bz10At L g₀ J sphTree2.X u) (z : Fin k → twoSpheres.S) (hz : Injective z)
    (hzn : ∀ i, ∀ p ∈ twoSpheres.nodes, z i ∉ p) (ι : Fin n ↪ Fin k) (v : L)
    (ζ : Form E2 twoSpheres) :
    (p1bz13Forget (p1bz13Set (X := twoSpheres) (p1bz13Map (X := twoSpheres) h (p1bz13Two P))
      z hz hzn) ι).Rep v ζ ↔ P.Rep v (ζ : Form E2 sphTree2.X) := by subst h; exact Iff.rfl

lemma p1kb5_setSph {k n : ℕ} {u u' : S2 → S2} (h : u' = u)
    (P : P1Bz10At L g₀ J sphere3 u) (z : Fin k → S2) (hz : Injective z)
    (hzn : ∀ i, ∀ p ∈ sphere3.nodes, z i ∉ p) (ι : Fin n ↪ Fin k) (v : L)
    (ζ : Form E2 sphere3) :
    (p1bz13Forget (p1bz13Set (X := sphere3) (p1bz13Map (X := sphere3) h P)
      z hz hzn) ι).Rep v ζ ↔ P.Rep v ζ := by subst h; exact Iff.rfl

lemma p1kb5_eq_out {m : ℕ} {d : ℝ} {α β : StableMap omS2 m 3 d} (h : α = β)
    (P : P1Bz10At L g₀ J β.dom β.u)
    {Q : ∀ β : StableMap omS2 m 3 d, L → Form E2 β.dom → Prop}
    (H : ∀ v ζ, P.Rep v ζ → Q β v ζ) : ∀ v ζ, (p1bz13Eq h P).Rep v ζ → Q α v ζ := by
  subst h; exact H

lemma p1kb5_eq_in {m : ℕ} {d : ℝ} {α β : StableMap omS2 m 3 d} (h : α = β)
    (P : P1Bz10At L g₀ J β.dom β.u)
    {Q : ∀ β : StableMap omS2 m 3 d, L → Form E2 β.dom → Prop}
    (H : ∀ v ζ, Q β v ζ → P.Rep v ζ) : ∀ v ζ, Q α v ζ → (p1bz13Eq h P).Rep v ζ := by
  subst h; exact H

end Eq

/-! ## 4. The normal forms -/

section Iso

variable {l κ : ℂ} (h : P1TripLam l κ)

/-- The nodal domain of the chart in the normal form. -/
lemma p1kb5_iso0 : ∃ (hz : P1NMarkAdm (p1kbZ l κ))
    (f : (p1NDomM _ hz).Iso (p1TripDom0F l κ h)), ∀ y, f.φ y = y := by
  have hz := p1kbZ_adm h
  exact ⟨hz, ⟨Diffeomorph.refl _ _ _, (NodalSurface.Iso.refl (p1NDomM _ hz)).holo,
    fun i => (p1kbZ_eq l κ i).symm, (NodalSurface.Iso.refl (p1NDomM _ hz)).nodes⟩, fun _ => rfl⟩

/-- The glued domain of the chart in the normal form. -/
lemma p1kb5_isoSa {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) :
    ∃ (hQ : Injective (p1kbQ a l κ)) (f : (p1nmSph _ hQ).Iso (p1TripDomSaF a l κ ha0 ha h)),
      ∀ y : S2, f.φ y = nodeSa_mob (nodeSa_c a) y := by
  have key : ∀ Q : Fin 3 → S2, p1ttQ a h = Q →
      ∃ (hQ : Injective Q) (f : (p1nmSph _ hQ).Iso (p1TripDomSaF a l κ ha0 ha h)),
        ∀ y : S2, f.φ y = nodeSa_mob (nodeSa_c a) y := by
    rintro _ rfl
    exact ⟨p1ttQ_injective ha0 ha h, p1ttNm ha0 ha h, fun y =>
      nodeSaMfd_mobC_apply (nodeSa_c_ne_one ha0 ha) (nodeSa_c_ne_I ha0 ha) y⟩
  exact key _ (p1kbQ_eq a h)

/-- The pull-back along the isomorphism with the normal form over `a = 0`. -/
lemma p1kb5_pull0 {hz : P1NMarkAdm (p1kbZ l κ)}
    (f : (p1NDomM _ hz).Iso (p1TripDom0F l κ h)) (hf : ∀ y : S2 ⊕ S2, f.φ y = y)
    (ζ : Form E2 twoSpheres) (y : S2 ⊕ S2) :
    f.pullbackForm (ζ : Form E2 (p1TripDom0F l κ h)) y = ζ y := by
  have key : ∀ (φ : S22 → S22), φ = id →
      (ζ (φ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ y : E2 →L[ℝ] E2) = ζ y := by
    rintro φ rfl
    rw [mfderiv_id]; exact ContinuousLinearMap.comp_id _
  exact key _ (funext hf)

/-- The pull-back along the isomorphism with the normal form over `a ≠ 0`. -/
lemma p1kb5_pull {a : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {hQ : Injective (p1kbQ a l κ)}
    (f : (p1nmSph _ hQ).Iso (p1TripDomSaF a l κ ha0 ha h))
    (hf : ∀ y : S2, f.φ y = nodeSa_mob (nodeSa_c a) y) (ζ : Form E2 sphere3) (z : S2) :
    f.pullbackForm (ζ : Form E2 (p1TripDomSaF a l κ ha0 ha h)) z = zwPull (t4kM a) ζ z := by
  have e : (f.φ : S2 → S2) = (t4kM a : S2 → S2) := funext fun y : S2 =>
    (hf y).trans (t4kM_eq ⟨ha0, ha⟩ y).symm
  have key : ∀ (φ ψ : S2 → S2), φ = ψ →
      (ζ (φ z)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ z : E2 →L[ℝ] E2) =
        (ζ (ψ z)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ z : E2 →L[ℝ] E2) := by
    rintro φ _ rfl; rfl
  exact key _ _ e

end Iso

/-! ## 5. At the points of the chart -/

section Chart

variable {C : NTChart sphTree2 ntCentre2} {D : P1hgDat} (F : P1hyFit C D)
  (hle : P1NBLe C) (hE : P1TripObjE0 C)
  (h : P1hgOK (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) D)

local notation "ΦT" => p1bcTFam C
local notation "OT" => p1hgO C isCutoff_stdCutoff D

set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- The modulus of a point. -/
abbrev p1kbK (D : P1hgDat) (x : (parDom (ℂ × (Fin sphTree2.k → ℂ)) (ntEuSc C)) 0) : ℂ :=
  D.κ₀ + x.1.1

/-- The realisation over `a = 0` on the nodal sphere. -/
lemma p1kb5_rep0 (x : OT) (ha0 : x.1.1.2 p1nbJ = 0) (v : p1fLU (ΦT) x.1.1)
    (ζ : Form E2 sphTree2.X) : (p1hyAt0 F h x ha0).Rep v ζ ↔
      (∀ y, (p1htDi (X := sphTree2.X) D.A.c (ntExp ntCentre2 C.L (ntKEta C x.1.2)) y).comp (ζ y) ∈
        sphTree2.X.antiLinearForms jStd (ntExp ntCentre2 C.L (ntKEta C x.1.2) y) y) ∧
      repC (fun y => (Ring.inverse (C.L.transport jStd (ntCentre2.fold y) (ntKEta C x.1.2 y))).comp
        ((p1htDi (X := sphTree2.X) D.A.c (ntExp ntCentre2 C.L (ntKEta C x.1.2)) y).comp (ζ y)))
          v.1.down.1 := Iff.rfl

/-- The realisation over `a ≠ 0` on `S²`. -/
lemma p1kb5_repSa (x : OT) (ha0 : x.1.1.2 p1nbJ ≠ 0) (v : p1fLU (ΦT) x.1.1)
    (ζ : Form E2 sphere3) : (p1hyAtSa F h x ha0).Rep v ζ ↔
      (∀ y : S2, (p1htDi (X := sphere3) (p1htCc D.A (x.1.1.2 p1nbJ))
        (p1bz12U (x.1.1.2 p1nbJ) (ntKEta C x.1.2) p1bxId) y).comp (ζ y) ∈
          sphere3.antiLinearForms jStd (p1bz12U (x.1.1.2 p1nbJ) (ntKEta C x.1.2) p1bxId y) y) ∧
      repC ((p1bu1TrN (show x.1.1.2 p1nbJ ∈ t4kΛ from ⟨ha0, p1hy_half x⟩) (ntKEta C x.1.2)
          (p1bu1_hU _)).B
        (p1bz12Pl (ntKEta C x.1.2) p1bxId (x.1.1.2 p1nbJ) (fun y : S2 =>
          (p1htDi (X := sphere3) (p1htCc D.A (x.1.1.2 p1nbJ))
            (p1bz12U (x.1.1.2 p1nbJ) (ntKEta C x.1.2) p1bxId) y).comp (ζ y))) :
              Form E2 sphTree2.X) v.1.down.1 := Iff.rfl

omit F in
lemma p1kb5_hun (x : OT) (H : NTZeroHypO C ntNodeDiscs_centre2 x.1.2) : ∀ z : sphTree2.X.S,
    IsUnit (C.L.transport jStd (ntCentre2.fold z) (ntKEta C x.1.2 z)) := H.unit

local notation "O₀" x:max => p1hgObj0 h (p1hgParC hle hE x)
local notation "Oₐ" x:max ha:max => p1hgObjSa h (p1hgParC hle hE x) ha

/-- The realisation over `a = 0` on the object of the chart. -/
def p1kb5R0 (x : OT) (ha0 : x.1.1.2 p1nbJ = 0) :
    P1Bz10At (p1fLU (ΦT) x.1.1) (p1hyg F h x) (p1hyJ C x.1.1) (O₀ x).dom (O₀ x).u :=
  p1bz13Forget (p1bz13Set (X := twoSpheres) (p1bz13Map (X := twoSpheres)
      (p1hy_map0 F hle x.1.2) (p1bz13Two (p1hyAt0 F h x ha0)))
        (p1TripMarked D.l (p1hgParC hle hE x).κ)
        (p1TripMarked_adm_lam (p1hgOK_lam h (p1hgParC hle hE x))).inj
        (p1TripMarked_adm_lam (p1hgOK_lam h (p1hgParC hle hE x))).not_nodal) p1TripLab

/-- The realisation over `a ≠ 0` on the object of the chart. -/
def p1kb5RSa (x : OT) (ha0 : x.1.1.2 p1nbJ ≠ 0) :
    P1Bz10At (p1fLU (ΦT) x.1.1) (p1hyg F h x) (p1hyJ C x.1.1) (Oₐ x ha0).dom (Oₐ x ha0).u :=
  p1bz13Forget (p1bz13Set (X := sphere3) (p1bz13Map (X := sphere3)
      (p1hy_mapSa hle x.1.2 ⟨ha0, p1hy_half x⟩) (p1hyAtSa F h x ha0)) _
        (nodeSaMarkM_injective ha0 (p1hy_half x)
          (p1TripMarked_adm_lam (p1hgOK_lam h (p1hgParC hle hE x))).inj)
        (fun _ _ hp => absurd hp (notMem_empty _))) p1TripLab

lemma p1kb5_At0 (x : OT) (ha0 : x.1.1.2 p1nbJ = 0) : p1hyAt0' F hle hE h x ha0 =
    p1bz13Eq (p1hgObj_of_zero h (p1hgParC hle hE x) ha0) (p1kb5R0 F hle hE h x ha0) := rfl

lemma p1kb5_AtSa (x : OT) (ha0 : x.1.1.2 p1nbJ ≠ 0) : p1hyAtSa' F hle hE h x ha0 =
    p1bz13Eq (p1hgObj_of_ne h (p1hgParC hle hE x) ha0) (p1kb5RSa F hle hE h x ha0) := rfl

lemma p1kb5_R0_rep (x : OT) (ha0 : x.1.1.2 p1nbJ = 0) : (p1kb5R0 F hle hE h x ha0).Rep =
    (p1bz13Forget (p1bz13Set (X := twoSpheres) (p1bz13Map (X := twoSpheres)
      (p1hy_map0 F hle x.1.2) (p1bz13Two (p1hyAt0 F h x ha0)))
        (p1TripMarked D.l (p1hgParC hle hE x).κ)
        (p1TripMarked_adm_lam (p1hgOK_lam h (p1hgParC hle hE x))).inj
        (p1TripMarked_adm_lam (p1hgOK_lam h (p1hgParC hle hE x))).not_nodal) p1TripLab).Rep := rfl

lemma p1kb5_R0 (x : OT) (ha0 : x.1.1.2 p1nbJ = 0) (v : p1fLU (ΦT) x.1.1)
    (ζ : Form E2 (O₀ x).dom) : (p1kb5R0 F hle hE h x ha0).Rep v ζ ↔
      (p1hyAt0 F h x ha0).Rep v (ζ : Form E2 sphTree2.X) := by
  have := p1kb5_setTwo (p1hy_map0 F hle x.1.2) (p1hyAt0 F h x ha0)
    (p1TripMarked D.l (p1hgParC hle hE x).κ)
    (p1TripMarked_adm_lam (p1hgOK_lam h (p1hgParC hle hE x))).inj
    (p1TripMarked_adm_lam (p1hgOK_lam h (p1hgParC hle hE x))).not_nodal p1TripLab v ζ
  rw [← p1kb5_R0_rep] at this
  exact this

lemma p1kb5_RSa_rep (x : OT) (ha0 : x.1.1.2 p1nbJ ≠ 0) : (p1kb5RSa F hle hE h x ha0).Rep =
    (p1bz13Forget (p1bz13Set (X := sphere3) (p1bz13Map (X := sphere3)
      (p1hy_mapSa hle x.1.2 ⟨ha0, p1hy_half x⟩) (p1hyAtSa F h x ha0))
        (nodeSaMarkM (x.1.1.2 p1nbJ) (p1TripMarked D.l (p1hgParC hle hE x).κ)
          (p1TripMarked_core (p1hgOK_lam h (p1hgParC hle hE x))))
        (nodeSaMarkM_injective ha0 (p1hy_half x)
          (p1TripMarked_adm_lam (p1hgOK_lam h (p1hgParC hle hE x))).inj)
        (fun _ _ hp => absurd hp (notMem_empty _))) p1TripLab).Rep := rfl

lemma p1kb5_RSa (x : OT) (ha0 : x.1.1.2 p1nbJ ≠ 0) (v : p1fLU (ΦT) x.1.1)
    (ζ : Form E2 (Oₐ x ha0).dom) : (p1kb5RSa F hle hE h x ha0).Rep v ζ ↔
      (p1hyAtSa F h x ha0).Rep v (ζ : Form E2 sphere3) := by
  have := p1kb5_setSph (p1hy_mapSa hle x.1.2 ⟨ha0, p1hy_half x⟩) (p1hyAtSa F h x ha0)
    (nodeSaMarkM (x.1.1.2 p1nbJ) (p1TripMarked D.l (p1hgParC hle hE x).κ)
      (p1TripMarked_core (p1hgOK_lam h (p1hgParC hle hE x))))
    (nodeSaMarkM_injective ha0 (p1hy_half x)
      (p1TripMarked_adm_lam (p1hgOK_lam h (p1hgParC hle hE x))).inj)
    (fun _ _ hp => absurd hp (notMem_empty _)) p1TripLab v ζ
  rw [← p1kb5_RSa_rep] at this
  exact this

include F in
/-- The map of the object over `a = 0`. -/
lemma p1kb5_u0 (x : OT) (y : S2 ⊕ S2) : (O₀ x).u y =
    p1Mob (D.A.c y) (p1bxPre (ntKEta C x.1.2) y) :=
  (congrFun (p1hy_map0 F hle x.1.2) y).trans
    (congrArg (p1Mob (D.A.c y)) (congrFun (p1ka3_exp F.hL (ntKEta C x.1.2)) y))

/-- The map of the object over `a ≠ 0`. -/
lemma p1kb5_uSa (x : OT) (ha0 : x.1.1.2 p1nbJ ≠ 0) (y : S2) : (Oₐ x ha0).u y =
    p1Mob (p1htCc D.A (x.1.1.2 p1nbJ) y) (p1bz12U (x.1.1.2 p1nbJ) (ntKEta C x.1.2) p1bxId y) :=
  congrFun (p1hy_mapSa hle x.1.2 ⟨ha0, p1hy_half x⟩) y

lemma p1kb5_tm {a : ℂ} (ha : a ∈ t4kΛ) (y : S2) :
    (t4kM a).symm (nodeSa_mob (nodeSa_c a) y) = y := by
  rw [← t4kM_eq ha]; exact (t4kM a).left_inv y

/-- The same in the normal form. -/
lemma p1kb5_uSa' (x : OT) (ha0 : x.1.1.2 p1nbJ ≠ 0) (y : S2) :
    (Oₐ x ha0).u (nodeSa_mob (nodeSa_c (x.1.1.2 p1nbJ)) y) =
      p1Mob (p1hfC D.A (x.1.1.2 p1nbJ) y)
        (p1NGl stdCutoff (x.1.1.2 p1nbJ) (p1bxPre (ntKEta C x.1.2)) y) := by
  have e := p1kb5_tm (show x.1.1.2 p1nbJ ∈ t4kΛ from ⟨ha0, p1hy_half x⟩) y
  refine (p1kb5_uSa hle hE h x ha0 _).trans ?_
  exact congrArg (fun q : S2 => p1Mob (p1hfC D.A (x.1.1.2 p1nbJ) q)
    (p1NGl stdCutoff (x.1.1.2 p1nbJ) (p1bxPre (ntKEta C x.1.2)) q)) e

local notation "OUT" x:max => P1kbOut C D.A (p1kbZ D.l (p1kbK D x.1))
  (p1kbQ (x.1.1.2 p1nbJ) D.l (p1kbK D x.1)) (x.1.1.2 p1nbJ) (ntKEta C x.1.2)
local notation "INT" x:max => P1kbInt C D.A (p1kbZ D.l (p1kbK D x.1))
  (p1kbQ (x.1.1.2 p1nbJ) D.l (p1kbK D x.1)) (x.1.1.2 p1nbJ) (ntKEta C x.1.2)

/-- The form represented by a vector over `a = 0`, on the object of the chart. -/
lemma p1kb5_out0' (x : OT) (ha0 : x.1.1.2 p1nbJ = 0) (v : p1fLU (ΦT) x.1.1)
    (ζ : Form E2 (O₀ x).dom) (hv : (p1kb5R0 F hle hE h x ha0).Rep v ζ) :
    (∀ y, ζ y ∈ (O₀ x).dom.antiLinearForms jStd ((O₀ x).u y) y) ∧ (OUT x) v.1.down (O₀ x) ζ := by
  have h1 := (p1kb5_rep0 F h x ha0 v ζ).1 ((p1kb5_R0 F hle hE h x ha0 v ζ).1 hv)
  obtain ⟨m1, G, m2, m3, m4⟩ := p1ka3_zero_out F.hL D.A (ntKEta C x.1.2)
    (p1kb5_hun x (p1hy_hyp F x).1) h1.1 h1.2
  have hu := p1kb5_u0 F hle hE h x
  refine ⟨fun y => ?_, ⟨fun _ => ?_, fun h' => absurd ha0 h'⟩⟩
  · rw [hu y]; exact m1 y
  · obtain ⟨hz, f, hf⟩ := p1kb5_iso0 (p1hgOK_lam h (p1hgParC hle hE x))
    exact ⟨hz, G, m2, m3, f, fun y => (congrArg (O₀ x).u (hf y)).trans (hu y), fun y =>
      (p1kb5_pull0 _ f hf ζ y).trans (m4 y)⟩

/-- The form represented by a vector over `a ≠ 0`, on the object of the chart. -/
lemma p1kb5_outSa' (x : OT) (ha0 : x.1.1.2 p1nbJ ≠ 0) (v : p1fLU (ΦT) x.1.1)
    (ζ : Form E2 (Oₐ x ha0).dom) (hv : (p1kb5RSa F hle hE h x ha0).Rep v ζ) :
    (∀ y, ζ y ∈ (Oₐ x ha0).dom.antiLinearForms jStd ((Oₐ x ha0).u y) y) ∧
      (OUT x) v.1.down (Oₐ x ha0) ζ := by
  have h1 := (p1kb5_repSa F h x ha0 v ζ).1 ((p1kb5_RSa F hle hE h x ha0 v ζ).1 hv)
  obtain ⟨m1, G, m2, m3, m4⟩ := p1ka3_ne_out ⟨ha0, p1hy_half x⟩ D.A (ntKEta C x.1.2) h1.1 h1.2
  refine ⟨fun y => ?_, ⟨fun h' => absurd h' ha0, fun _ => ?_⟩⟩
  · rw [p1kb5_uSa hle hE h x ha0 y]; exact m1 y
  · obtain ⟨hQ, f, hf⟩ := p1kb5_isoSa (p1hgOK_lam h (p1hgParC hle hE x)) ha0 (p1hy_half x)
    exact ⟨hQ, G, m2, m3, f, fun y => (congrArg (Oₐ x ha0).u (hf y)).trans
      (p1kb5_uSa' hle hE h x ha0 y), fun y => (p1kb5_pull _ f hf ζ y).trans (m4 y)⟩

/-- The converse over `a = 0`, on the object of the chart. -/
lemma p1kb5_in0' (x : OT) (ha0 : x.1.1.2 p1nbJ = 0) (w : (ntFib C) 0) (v : p1fLU (ΦT) x.1.1)
    (ζ : Form E2 (O₀ x).dom) (hv : v.1.down = p1b3Rho C (fun _ => x.1.1.2 p1nbJ) 0 w)
    (h1 : ∀ y, ζ y ∈ (O₀ x).dom.antiLinearForms jStd ((O₀ x).u y) y)
    (h2 : (INT x) w (O₀ x) ζ) : (p1kb5R0 F hle hE h x ha0).Rep v ζ := by
  have hu := p1kb5_u0 F hle hE h x
  obtain ⟨hz, f, hf⟩ := p1kb5_iso0 (p1hgOK_lam h (p1hgParC hle hE x))
  obtain ⟨hz', G, m3, m4⟩ := h2.zero ha0
  have m5 := m4 f fun y => (congrArg (O₀ x).u (hf y)).trans (hu y)
  have e : v.1.down = w := by rw [hv, ha0]; exact p1b3Rho_zero C w
  have m6 := p1ka3_zero_in (w := w) F.hL D.A (ntKEta C x.1.2)
    (p1kb5_hun x (p1hy_hyp F x).1) (ζ := ζ)
    (fun y => by have := h1 y; rw [hu y] at this; exact this) m3 fun y =>
      (p1kb5_pull0 _ f hf ζ y).symm.trans (m5 y)
  rw [← e] at m6
  exact (p1kb5_R0 F hle hE h x ha0 v ζ).2 ((p1kb5_rep0 F h x ha0 v ζ).2 m6)

/-- The converse over `a ≠ 0`, on the object of the chart. -/
lemma p1kb5_inSa' (x : OT) (ha0 : x.1.1.2 p1nbJ ≠ 0) (w : (ntFib C) 0) (v : p1fLU (ΦT) x.1.1)
    (ζ : Form E2 (Oₐ x ha0).dom) (hv : v.1.down = p1b3Rho C (fun _ => x.1.1.2 p1nbJ) 0 w)
    (h1 : ∀ y, ζ y ∈ (Oₐ x ha0).dom.antiLinearForms jStd ((Oₐ x ha0).u y) y)
    (h2 : (INT x) w (Oₐ x ha0) ζ) : (p1kb5RSa F hle hE h x ha0).Rep v ζ := by
  obtain ⟨hQ, f, hf⟩ := p1kb5_isoSa (p1hgOK_lam h (p1hgParC hle hE x)) ha0 (p1hy_half x)
  obtain ⟨hQ', G, m3, m4⟩ := h2.ne ha0
  have m5 := m4 f fun y => (congrArg (Oₐ x ha0).u (hf y)).trans (p1kb5_uSa' hle hE h x ha0 y)
  have m6 := p1ka3_ne_in ⟨ha0, p1hy_half x⟩ D.A (ntKEta C x.1.2) F.hs0
    ((norm_le_pi_norm _ p1nbJ).trans_lt (p1hy_mem_O x.2).1) (w := w) (ζ := ζ)
    (fun y => by have := h1 y; rw [p1kb5_uSa hle hE h x ha0 y] at this; exact this) m3
    fun z => (p1kb5_pull _ f hf ζ z).symm.trans (m5 z)
  rw [← hv] at m6
  exact (p1kb5_RSa F hle hE h x ha0 v ζ).2 ((p1kb5_repSa F h x ha0 v ζ).2 m6)

/-- **The form represented by a vector of the fibre**: it is anti-linear along the map of the
object, and in the normal form it is `dM ∘ (Γ F)` with `F` represented by the vector. -/
theorem p1kb5_out (x : OT) (v : p1fLU (ΦT) x.1.1) (ζ : Form E2 (p1hyOb hle hE h x).dom)
    (hv : (p1hyAt F hle hE h x).Rep v ζ) :
    (∀ y, ζ y ∈ (p1hyOb hle hE h x).dom.antiLinearForms jStd ((p1hyOb hle hE h x).u y) y) ∧
      (OUT x) v.1.down (p1hyOb hle hE h x) ζ := by
  by_cases ha0 : x.1.1.2 p1nbJ = 0
  · rw [p1hyAt, dif_pos ha0, p1kb5_At0] at hv
    exact p1kb5_eq_out (p1hgObj_of_zero h (p1hgParC hle hE x) ha0) _
      (Q := fun β v ζ => (∀ y, ζ y ∈ β.dom.antiLinearForms jStd (β.u y) y) ∧
        (OUT x) v.1.down β ζ) (p1kb5_out0' F hle hE h x ha0) v ζ hv
  · rw [p1hyAt, dif_neg ha0, p1kb5_AtSa] at hv
    exact p1kb5_eq_out (p1hgObj_of_ne h (p1hgParC hle hE x) ha0) _
      (Q := fun β v ζ => (∀ y, ζ y ∈ β.dom.antiLinearForms jStd (β.u y) y) ∧
        (OUT x) v.1.down β ζ) (p1kb5_outSa' F hle hE h x ha0) v ζ hv

/-- **The converse**: the vector `ρ_a w` represents the form which is `dM ∘ (Γ F)` in the normal
form, with `F` represented by `w`. -/
theorem p1kb5_in (x : OT) (w : (ntFib C) 0) (v : p1fLU (ΦT) x.1.1)
    (ζ : Form E2 (p1hyOb hle hE h x).dom)
    (hv : v.1.down = p1b3Rho C (fun _ => x.1.1.2 p1nbJ) 0 w)
    (H : (∀ y, ζ y ∈ (p1hyOb hle hE h x).dom.antiLinearForms jStd ((p1hyOb hle hE h x).u y) y) ∧
      (INT x) w (p1hyOb hle hE h x) ζ) :
    (p1hyAt F hle hE h x).Rep v ζ := by
  by_cases ha0 : x.1.1.2 p1nbJ = 0
  · rw [p1hyAt, dif_pos ha0, p1kb5_At0]
    exact p1kb5_eq_in (p1hgObj_of_zero h (p1hgParC hle hE x) ha0) _
      (Q := fun β v ζ => v.1.down = p1b3Rho C (fun _ => x.1.1.2 p1nbJ) 0 w ∧
        (∀ y, ζ y ∈ β.dom.antiLinearForms jStd (β.u y) y) ∧ (INT x) w β ζ)
      (fun v ζ k => p1kb5_in0' F hle hE h x ha0 w v ζ k.1 k.2.1 k.2.2) v ζ ⟨hv, H⟩
  · rw [p1hyAt, dif_neg ha0, p1kb5_AtSa]
    exact p1kb5_eq_in (p1hgObj_of_ne h (p1hgParC hle hE x) ha0) _
      (Q := fun β v ζ => v.1.down = p1b3Rho C (fun _ => x.1.1.2 p1nbJ) 0 w ∧
        (∀ y, ζ y ∈ β.dom.antiLinearForms jStd (β.u y) y) ∧ (INT x) w β ζ)
      (fun v ζ k => p1kb5_inSa' F hle hE h x ha0 w v ζ k.1 k.2.1 k.2.2) v ζ ⟨hv, H⟩

end Chart

end GWMemoir
