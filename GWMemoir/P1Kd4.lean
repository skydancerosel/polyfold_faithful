import GWMemoir.P1Kd3
import GWMemoir.P1BunU14
import GWMemoir.P1Ka3

/-!
# The forms of a twisted chart on the chain in the normal form

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), §3.1 (pp. 63–70) and Theorem 1.12 (p. 9), for the charts of `GWMemoir.P1Hh4` with the
realisations `GWMemoir.p1hzAt`.

A vector of the fibre over a point `(a, η)` represents the form `dM_{A_a} ∘ h_a(Γ F)`, where `F` is
an anti-linear form on the chain represented by the vector and `h_a` is the gluing of forms of the
type of `a`.

* `P1kdTy`: a condition on the domain, the parameters of the target, the map and the form, for the
  normal forms of the four types; `P1kdOut`, `P1kdInt`: the relation of a form on an object with the
  normal form, along one and along every isomorphism;
* `p1kd4_glu_out`, `p1kd4_glu_in`: the two directions for a gluing `P1byGl`;
* **`p1kd4_out`**, **`p1kd4_in`**: the two directions for the chart, over all four types.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The relation -/

section Rel

/-- **The normal forms of the four types**: for the parameters `a = (a₁, a₂)`, the section `η` and
the labels `τ`, a form `F` with `K F` satisfies the condition `R` on the domain, the parameters of
the target, the map and the glued form. -/
structure P1kdTy (A : P1hdTw chain3.X) (τ : Equiv.Perm (Fin 3)) (a : ℂ × ℂ)
    (η : Section E2 chain3.X) (K : Form E2 chain3.X → Prop)
    (R : ∀ X : NodalSurface 3, (X.S → p1Conf3) → (X.S → S2) → Form E2 X → Prop) : Prop where
  t00 : a.1 = 0 → a.2 = 0 → ∃ F, K F ∧ R (chain3Dom τ) A.c (p1byU η) (p1bucL η F)
  t01 : a.1 = 0 → a.2 ≠ 0 → ∃ (hm : P1NMarkAdm fun i => p1cdZ01 (nodeSa_c a.2) (p1cdLab τ i))
    (F : Form E2 chain3.X), K F ∧ R (p1NDomM _ hm) (p1hhC01 A a.2)
      (p1cgGl01 (p1byU η) stdCutoff a.2) (p1byTwo (p1byCmp 0 (p1bucL η F))
        (p1byRot (p1bucPf a.2 (p1cgW2 (p1byU η)) (p1byPull1 (p1bucL η F)))))
  t10 : a.1 ≠ 0 → a.2 = 0 → ∃ (hm : P1NMarkAdm fun i => p1cdZ10 (nodeSa_c a.1) (p1cdLab τ i))
    (F : Form E2 chain3.X), K F ∧ R (p1NDomM _ hm) (p1hhC10 A a.1)
      (p1cgGl10 (p1byU η) stdCutoff a.1) (p1bucGf a.1 (p1byU η) (p1bucL η F))
  t11 : a.1 ≠ 0 → a.2 ≠ 0 →
    ∃ (hm : Injective fun i => p1cdW (nodeSa_c a.1) (nodeSa_c a.2) (p1cdLab τ i))
      (F : Form E2 chain3.X), K F ∧ R (p1nmSph _ hm) (p1hhC11 A a.1 a.2)
        (p1cgGl11 (p1byU η) stdCutoff a.1 a.2) (p1bucGl a.1 a.2 (p1byU η) (p1bucL η F))

variable (C : NTChart chain3 ntCentre3)

set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- **A form on an object is represented by `w`**, along an isomorphism with the normal form. -/
def P1kdOut (A : P1hdTw chain3.X) (τ : Equiv.Perm (Fin 3)) (a : ℂ × ℂ) (η : Section E2 chain3.X)
    (w : (ntFib C) 0) {d : ℝ} (α : StableMap omS2 3 3 d) (ζ : Form E2 α.dom) : Prop :=
  P1kdTy A τ a η (fun F => IsAntiOff jStd chain3.X ntCentre3.fold F ∧ repC F w.1)
    fun X c V Ψ => P1hnOut X c V α Ψ ζ

/-- The same along every isomorphism with the normal form. -/
def P1kdInt (A : P1hdTw chain3.X) (τ : Equiv.Perm (Fin 3)) (a : ℂ × ℂ) (η : Section E2 chain3.X)
    (w : (ntFib C) 0) {d : ℝ} (α : StableMap omS2 3 3 d) (ζ : Form E2 α.dom) : Prop :=
  P1kdTy A τ a η (fun F => repC F w.1) fun X c V Ψ => P1hnInt X c V α Ψ ζ

end Rel

/-! ## 2. The gluings -/

section Glu

variable {C : NTChart chain3 ntCentre3}

set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

variable {a : Fin chain3.k → ℂ} {m : ℕ} {X : NodalSurface m} {G : X.S → S2} {s : (ntFib C) 0}
  {H : Form E2 chain3.X → Form E2 X} {B : Form E2 X → Form E2 chain3.X}
  (HB : ∀ h, H (B h) = h) (BH : ∀ F, B (H F) = F - p1byTau a F)
  (c : X.S → p1Conf3) {η : Section E2 chain3.X}
  {hh : Form E2 chain3.X → Form E2 X} (hH : ∀ F, H F = hh (p1bucL η F))

include HB hH in
/-- **A represented form is `dM_c ∘ h(Γ F)`.** -/
theorem p1kd4_glu_out (hB : ∀ g : Form E2 X, (∀ y, g y ∈ X.antiLinearForms jStd (G y) y) →
      IsAntiOff jStd chain3.X ntCentre3.fold (B g)) {w : (ntFib C) 0} {ζ : Form E2 X}
    (h1 : ∀ y, (p1htDi c G y).comp (ζ y) ∈ X.antiLinearForms jStd (G y) y)
    (h2 : repC (B fun y => (p1htDi c G y).comp (ζ y)) w.1) :
    (∀ y, ζ y ∈ X.antiLinearForms jStd (p1Mob (c y) (G y)) y) ∧
      ∃ F : Form E2 chain3.X, (IsAntiOff jStd chain3.X ntCentre3.fold F ∧ repC F w.1) ∧
        ∀ y, ζ y = ((p1MobAut (c y)).d (G y)).comp (hh (p1bucL η F) y) := by
  refine ⟨fun y => p1ka3_anti_of_Di (h1 y), _, ⟨hB _ h1, h2⟩, fun y => ?_⟩
  rw [← hH, HB]
  exact (p1ka3_d_Di (c := c) (u := G) (y := y) (ζ y)).symm

include BH hH in
/-- **The converse**, for the vector `ρ_a w`. -/
theorem p1kd4_glu_in (hs0 : ∀ o, C.A.s0 o = 1) (hs : ‖a‖ < ntSpA1 C) (hlt : ∀ j, ‖a j‖ < 1 / 2)
    {w : (ntFib C) 0} {ζ : Form E2 X}
    (h1 : ∀ y, ζ y ∈ X.antiLinearForms jStd (p1Mob (c y) (G y)) y) {F : Form E2 chain3.X}
    (hF : repC F w.1) (h2 : ∀ y, ζ y = ((p1MobAut (c y)).d (G y)).comp (hh (p1bucL η F) y)) :
    (∀ y, (p1htDi c G y).comp (ζ y) ∈ X.antiLinearForms jStd (G y) y) ∧
      repC (B fun y => (p1htDi c G y).comp (ζ y)) (p1b3Rho C a 0 w).1 := by
  refine ⟨fun y => p1htDi_anti (h1 y), ?_⟩
  have e : (fun y => (p1htDi c G y).comp (ζ y)) = H F := funext fun y => by
    rw [h2 y, hH]; exact p1ka3_Di_d (c := c) (u := G) (y := y) _
  rw [e, BH]
  exact p1by_rho_rep C hs0 hs hlt hF

/-- **The realisation along a twisted map** in terms of the gluing. -/
theorem p1kd4_real {hs0 : ∀ o, C.A.s0 o = 1} {hs : ‖a‖ < ntSpA1 C} {hlt : ∀ j, ‖a j‖ < 1 / 2}
    {L : Type 1} [Zero L] {g₀ g : L} {J : L → L} {rd : L → (ntFib C) 0} {hinj : Injective rd}
    {hr0 : rd 0 = 0} {hfix : ∀ v, p1b3Rho C a 0 (rd v) = rd v}
    {hrJ : ∀ v, rd (J v) = p1bz9JC C 0 (rd v)} (Q : P1byGl C a X G (rd g₀)) {E : P1hzGl Q}
    {A : P1hdTw chain3.X} {s₁ : ℝ} {hA : P1hhFlat A (p1hfRho s₁)}
    {hR : ∀ j, a j ≠ 0 → s₁ + 1 ≤ glLength (a j) / 2} {η : Section E2 chain3.X} {x : (ntEuSc C) 0}
    {hx : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1}
    {B : P1hdTw X} {hu : ∀ y ∉ X.nodalPts, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) G y}
    {hZ : Q.H (p1hzS A η) = fun y => p1htZ X B.c y (G y)}
    {hg : rd g = rd g₀ + p1hzOp A C hs0 x} (v : L) (ζ : Form E2 X) :
    (p1hzReal (J := J) hs0 hs hlt rd hinj hr0 hfix hrJ Q E hA hR hx B hu hZ hg).Rep v ζ ↔
      (∀ y, (p1htDi B.c G y).comp (ζ y) ∈ X.antiLinearForms jStd (G y) y) ∧
        repC (Q.B fun y => (p1htDi B.c G y).comp (ζ y)) (rd v).1 := by
  have e : (p1hzReal (J := J) hs0 hs hlt rd hinj hr0 hfix hrJ Q E hA hR hx B hu hZ hg).Rep v ζ ↔
      (∀ y : X.S, (jStd.J (G y)).comp ((p1htDi B.c G y).comp (ζ y)) =
          -(((p1htDi B.c G y).comp (ζ y)).comp (X.j.J y))) ∧
        repC (Q.B (p1byDi p1bxId G fun y => (p1htDi B.c G y).comp (ζ y))) (rd v).1 := Iff.rfl
  rw [e, p1hz_Di_id]
  refine and_congr (forall_congr' fun y => ?_) Iff.rfl
  rw [NodalSurface.mem_antiLinearForms]
  exact ContinuousLinearMap.ext_iff

end Glu

/-! ## 3. Over `a = 0` -/

section Zero

variable {C : NTChart chain3 ntCentre3} (hL : C.L = p1NLoc) (c : chain3.X.S → p1Conf3)
  {η : Section E2 chain3.X}

set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

include hL in
/-- **A represented form over `a = 0`** is `dM_c ∘ Γ F`. -/
theorem p1kd4_zero_out (hun : ∀ y, IsUnit (p1byLg η y)) {w : (ntFib C) 0} {ζ : Form E2 chain3.X}
    (h1 : ∀ y, (p1htDi c (ntExp ntCentre3 C.L η) y).comp (ζ y) ∈
      chain3.X.antiLinearForms jStd (ntExp ntCentre3 C.L η y) y)
    (h2 : repC (fun y => (Ring.inverse (C.L.transport jStd (ntCentre3.fold y) (η y))).comp
      ((p1htDi c (ntExp ntCentre3 C.L η) y).comp (ζ y))) w.1) :
    (∀ y, ζ y ∈ chain3.X.antiLinearForms jStd (p1Mob (c y) (p1byU η y)) y) ∧
      ∃ F : Form E2 chain3.X, (IsAntiOff jStd chain3.X ntCentre3.fold F ∧ repC F w.1) ∧
        ∀ y, ζ y = ((p1MobAut (c y)).d (p1byU η y)).comp (p1bucL η F y) := by
  rw [hL] at h1 h2
  refine ⟨fun y => p1ka3_anti_of_Di (h1 y), _, ⟨fun y _ => ?_, h2⟩, fun y => ?_⟩
  · refine (NodalSurface.mem_antiLinearForms _ _).2 fun v => ?_
    have k1 := (NodalSurface.mem_antiLinearForms _ _).1 (h1 y) v
    set u : E2 → E2 := fun v => (p1htDi c (p1byU η) y) (ζ y v) with hu
    have k3 : ∀ x : E2, p1byLg η y (p1byLi η y x) = x := fun x =>
      congrArg (fun T : E2 →L[ℝ] E2 => T x) (p1byLg_Li hun y)
    have k4 : ∀ x : E2, p1byLi η y (p1byLg η y x) = x := fun x =>
      congrArg (fun T : E2 →L[ℝ] E2 => T x) (p1byLi_Lg hun y)
    have k2 : p1byLg η y (jStd.J (ntCentre3.fold y) (p1byLi η y (u v))) =
        jStd.J (p1byU η y) (p1byLg η y (p1byLi η y (u v))) :=
      congrArg (fun T : E2 →L[ℝ] E2 => T (p1byLi η y (u v))) (p1byLg_J η y)
    rw [k3] at k2
    have k5 : jStd.J (p1byU η y) (u v) = -(u (chain3.X.j.J y v)) := k1
    rw [k5] at k2
    have k6 := congrArg (p1byLi η y) k2
    rw [k4, map_neg] at k6
    exact k6
  · refine (p1ka3_d_Di (c := c) (u := p1byU η) (y := y) (ζ y)).symm.trans (congrArg
      (fun T : E2 →L[ℝ] E2 => ((p1MobAut (c y)).d (p1byU η y)).comp T) ?_)
    change _ = (p1byLg η y).comp ((p1byLi η y).comp _)
    rw [← ContinuousLinearMap.comp_assoc, p1byLg_Li hun, ContinuousLinearMap.id_comp]

include hL in
/-- The converse. -/
theorem p1kd4_zero_in (hun : ∀ y, IsUnit (p1byLg η y)) {w : (ntFib C) 0} {ζ : Form E2 chain3.X}
    (h1 : ∀ y, ζ y ∈ chain3.X.antiLinearForms jStd (p1Mob (c y) (p1byU η y)) y)
    {F : Form E2 chain3.X} (hF : repC F w.1)
    (h2 : ∀ y, ζ y = ((p1MobAut (c y)).d (p1byU η y)).comp (p1bucL η F y)) :
    (∀ y, (p1htDi c (ntExp ntCentre3 C.L η) y).comp (ζ y) ∈
      chain3.X.antiLinearForms jStd (ntExp ntCentre3 C.L η y) y) ∧
    repC (fun y => (Ring.inverse (C.L.transport jStd (ntCentre3.fold y) (η y))).comp
      ((p1htDi c (ntExp ntCentre3 C.L η) y).comp (ζ y))) w.1 := by
  rw [hL]
  refine ⟨fun y => p1htDi_anti (h1 y), ?_⟩
  have e : (fun y => (Ring.inverse (p1NLoc.transport jStd (ntCentre3.fold y) (η y))).comp
      ((p1htDi c (ntExp ntCentre3 p1NLoc η) y).comp (ζ y))) = F := funext fun y => by
    have k : (p1htDi c (ntExp ntCentre3 p1NLoc η) y).comp (ζ y) = p1bucL η F y := by
      rw [h2 y]; exact p1ka3_Di_d (c := c) (u := p1byU η) (y := y) _
    rw [k]
    change (p1byLi η y).comp ((p1byLg η y).comp (F y)) = F y
    rw [← ContinuousLinearMap.comp_assoc, p1byLi_Lg hun, ContinuousLinearMap.id_comp]
  rw [e]; exact hF

end Zero

/-! ## 4. At the points of the chart -/

section Eq

variable {L : Type 1} [Zero L] {g : L} {J : L → L}

lemma p1kd4_obj_out {n k : ℕ} {d : ℝ} {α β : StableMap omS2 n k d} (e : α = β)
    (P : P1htReal L g J β.dom β.u) {Q : ∀ γ : StableMap omS2 n k d, L → Form E2 γ.dom → Prop}
    (H : ∀ v ζ, P.Rep v ζ → Q β v ζ) : ∀ v ζ, (p1hzObj e P).Rep v ζ → Q α v ζ := by
  subst e; exact H

lemma p1kd4_obj_in {n k : ℕ} {d : ℝ} {α β : StableMap omS2 n k d} (e : α = β)
    (P : P1htReal L g J β.dom β.u) {Q : ∀ γ : StableMap omS2 n k d, L → Form E2 γ.dom → Prop}
    (H : ∀ v ζ, Q β v ζ → P.Rep v ζ) : ∀ v ζ, Q α v ζ → (p1hzObj e P).Rep v ζ := by
  subst e; exact H

/-- The normal form of a domain is isomorphic to the domain by the identity. -/
lemma p1kd4_id_out {X : NodalSurface 3} {d : ℝ} {α : StableMap omS2 3 3 d} (e : X = α.dom)
    {c : X.S → p1Conf3} {V : X.S → S2} {Ψ ζ₀ : Form E2 X} {ζ : Form E2 α.dom} (hz : HEq ζ ζ₀)
    (hu : HEq α.u fun y => p1Mob (c y) (V y))
    (h : ∀ y, ζ₀ y = ((p1MobAut (c y)).d (V y)).comp (Ψ y)) : P1hnOut X c V α Ψ ζ := by
  obtain ⟨X', u, p1, p2, p3, p4⟩ := α
  subst e
  cases eq_of_heq hz
  cases eq_of_heq hu
  refine ⟨NodalSurface.Iso.refl X, fun y => rfl, fun y => ?_⟩
  rw [NodalSurface.Iso.pullbackForm_of_eq_id _ (fun x => rfl)]
  exact h y

lemma p1kd4_id_in {X : NodalSurface 3} {d : ℝ} {α : StableMap omS2 3 3 d} (e : X = α.dom)
    {c : X.S → p1Conf3} {V : X.S → S2} {Ψ ζ₀ : Form E2 X} {ζ : Form E2 α.dom} (hz : HEq ζ ζ₀)
    (hu : HEq α.u fun y => p1Mob (c y) (V y)) (h : P1hnInt X c V α Ψ ζ) :
    ∀ y, ζ₀ y = ((p1MobAut (c y)).d (V y)).comp (Ψ y) := by
  obtain ⟨X', u, p1, p2, p3, p4⟩ := α
  subst e
  cases eq_of_heq hz
  cases eq_of_heq hu
  intro y
  have := h (NodalSurface.Iso.refl X) (fun y => rfl) y
  rwa [NodalSurface.Iso.pullbackForm_of_eq_id _ (fun x => rfl)] at this

end Eq

section Chart

variable {C : NTChart chain3 ntCentre3} {D : P1hhDat} (F : P1hzFit C D.r) (h : P1hhOK C D)
  (x : p1hhO C isCutoff_stdCutoff D)

/-- The statement on a form on the object with the slice points, after these are forgotten. -/
def p1kd4QO (C : NTChart chain3 ntCentre3) (D : P1hhDat) (a : ℂ × ℂ) (η : Section E2 chain3.X)
    (w : (ntFib C) 0) (γ : StableMap omS2 5 3 (C.δ 0)) (ζ : Form E2 γ.dom) : Prop :=
  (∀ y, ζ y ∈ γ.dom.antiLinearForms jStd (γ.u y) y) ∧
    ∀ hs, P1kdOut C D.A D.lab a η w (γ.forgetMarked (p1cdLab D.lab) hs) ζ

def p1kd4QI (C : NTChart chain3 ntCentre3) (D : P1hhDat) (a : ℂ × ℂ) (η : Section E2 chain3.X)
    (w : (ntFib C) 0) (γ : StableMap omS2 5 3 (C.δ 0)) (ζ : Form E2 γ.dom) : Prop :=
  (∀ y, ζ y ∈ γ.dom.antiLinearForms jStd (γ.u y) y) ∧
    ∃ hs, P1kdInt C D.A D.lab a η w (γ.forgetMarked (p1cdLab D.lab) hs) ζ

include F in
lemma p1kd4_unit : ∀ y, IsUnit (p1byLg (ntKEta C x.1.2) y) :=
  fun y => p1by_unit (p := p1bcCL C 0 x.1) F.hL (p1hz_reg F x).1 y

lemma p1kd4_adm01 (h₂ : x.1.1.2 ≠ 0) :
    P1NMarkAdm fun i => p1cdZ01 (nodeSa_c x.1.1.2) (p1cdLab D.lab i) :=
  have hA := p1cdAdm01 (p1cdPar_c h₂ (p1hh_half₂ x))
  ⟨hA.inj.comp (p1cdLab D.lab).injective, fun _ => hA.not_nodal _,
    p1co01F_ghost D.lab (p1cdPar_c h₂ (p1hh_half₂ x))⟩

lemma p1kd4_adm10 (h₁ : x.1.1.1 ≠ 0) :
    P1NMarkAdm fun i => p1cdZ10 (nodeSa_c x.1.1.1) (p1cdLab D.lab i) :=
  have hA := p1cdAdm10 (p1cdPar_c h₁ (p1hh_half₁ x))
  ⟨hA.inj.comp (p1cdLab D.lab).injective, fun _ => hA.not_nodal _,
    p1co10F_ghost D.lab (p1cdPar_c h₁ (p1hh_half₁ x))⟩

lemma p1kd4_inj11 (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 ≠ 0) :
    Injective fun i => p1cdW (nodeSa_c x.1.1.1) (nodeSa_c x.1.1.2) (p1cdLab D.lab i) :=
  (p1cdW_injective (p1cdPar_c h₁ (p1hh_half₁ x)) (p1cdPar_c h₂ (p1hh_half₂ x))).comp
    (p1cdLab D.lab).injective

/-- Type `00`. -/
lemma p1kd4_out00 (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 = 0) (v : p1hzL x) (ζ : Form E2 chain3.X)
    (hv : (p1hzR00 F h x h₁ h₂).Rep v ζ) :
    p1kd4QO C D x.1.1 (ntKEta C x.1.2) (p1hzRd x v) (p1hhObj00 h x) ζ := by
  obtain ⟨k1, k2⟩ := hv
  obtain ⟨m1, G, m2, m3⟩ := p1kd4_zero_out F.hL D.A.c (p1kd4_unit F x) k1 k2
  have hU := p1hz_U F x
  refine ⟨fun y => ?_, fun hs => ⟨fun _ _ => ⟨G, m2, ?_⟩, fun _ h' => absurd h₂ h',
    fun h' => absurd h₁ h', fun h' => absurd h₁ h'⟩⟩
  · have := m1 y
    rw [hU] at this; exact this
  · refine p1kd4_id_out (X := chain3Dom D.lab) (ζ₀ := ζ) rfl HEq.rfl (heq_of_eq ?_) m3
    funext y
    change p1Mob (D.A.c y) (p1hhU C x.1.2 y) = _
    rw [hU]

/-- The gluing of type `01` at a point of the chart. -/
def p1kd4Q01 (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 ≠ 0) : P1byGl C (p1bcCL C 0 x.1).1 twoSpheres
    (p1cgGl01 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.2) (p1hzRd x (p1hzg₀ F x)) :=
  have hd := p1hz_data F x
  have hr := p1hz_reg F x
  p1byA01 F.hL F.h1 (p1hz_capBall F) hd.1 hd.2.1 hd.2.2 hr.1 (p1hz_half x) hr.2 h₁ h₂

lemma p1kd4_rep01 (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 ≠ 0) (v : p1hzL x) (ζ : Form E2 twoSpheres) :
    (p1hzR01 F h x h₁ h₂).Rep v ζ ↔
      (∀ y, (p1htDi (p1hhC01 D.A x.1.1.2) (p1cgGl01 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.2) y).comp (ζ y) ∈ twoSpheres.antiLinearForms jStd
          (p1cgGl01 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.2 y) y) ∧
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          ((p1kd4Q01 F x h₁ h₂).B fun y => (p1htDi (p1hhC01 D.A x.1.1.2)
            (p1cgGl01 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.2) y).comp (ζ y)) (p1hzRd x v).1 := by
  unfold p1hzR01
  exact p1kd4_real _ v ζ

lemma p1kd4_H01 (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 ≠ 0) (Φ : Form E2 chain3.X) :
    (p1kd4Q01 F x h₁ h₂).H Φ = (fun Φ => p1byTwo (p1byCmp 0 Φ) (p1byRot (p1bucPf x.1.1.2
      (p1cgW2 (p1byU (ntKEta C x.1.2))) (p1byPull1 Φ))))
      (p1bucL (ntKEta C x.1.2) Φ) :=
  p1buc8_H01 (p1kd4_unit F x) ⟨h₂, p1hh_half₂ x⟩ Φ

lemma p1kd4_B01 (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 ≠ 0) (g : Form E2 twoSpheres)
    (hg : ∀ y, g y ∈ twoSpheres.antiLinearForms jStd (p1cgGl01 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.2 y) y) :
    IsAntiOff jStd chain3.X ntCentre3.fold ((p1kd4Q01 F x h₁ h₂).B g) :=
  p1buc14_antiB01 (p1kd4_unit F x) ⟨h₂, p1hh_half₂ x⟩ hg

/-- The gluing of type `10` at a point of the chart. -/
def p1kd4Q10 (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 = 0) : P1byGl C (p1bcCL C 0 x.1).1 twoSpheres
    (p1cgGl10 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.1) (p1hzRd x (p1hzg₀ F x)) :=
  have hd := p1hz_data F x
  have hr := p1hz_reg F x
  p1byA10 F.hL F.h1 (p1hz_capBall F) hd.1 hd.2.1 hd.2.2 hr.1 (p1hz_half x) hr.2 h₁ h₂

lemma p1kd4_rep10 (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 = 0) (v : p1hzL x) (ζ : Form E2 twoSpheres) :
    (p1hzR10 F h x h₁ h₂).Rep v ζ ↔
      (∀ y, (p1htDi (p1hhC10 D.A x.1.1.1) (p1cgGl10 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.1) y).comp (ζ y) ∈ twoSpheres.antiLinearForms jStd
          (p1cgGl10 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.1 y) y) ∧
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          ((p1kd4Q10 F x h₁ h₂).B fun y => (p1htDi (p1hhC10 D.A x.1.1.1)
            (p1cgGl10 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.1) y).comp (ζ y)) (p1hzRd x v).1 := by
  unfold p1hzR10
  exact p1kd4_real _ v ζ

lemma p1kd4_H10 (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 = 0) (Φ : Form E2 chain3.X) :
    (p1kd4Q10 F x h₁ h₂).H Φ = (fun Φ => p1bucGf x.1.1.1 (p1byU (ntKEta C x.1.2)) Φ)
      (p1bucL (ntKEta C x.1.2) Φ) :=
  p1buc8_H10 (p1kd4_unit F x) ⟨h₁, p1hh_half₁ x⟩ Φ

lemma p1kd4_B10 (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 = 0) (g : Form E2 twoSpheres)
    (hg : ∀ y, g y ∈ twoSpheres.antiLinearForms jStd (p1cgGl10 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.1 y) y) :
    IsAntiOff jStd chain3.X ntCentre3.fold ((p1kd4Q10 F x h₁ h₂).B g) :=
  p1buc14_antiB10 (p1kd4_unit F x) ⟨h₁, p1hh_half₁ x⟩ hg

/-- The realisation of type `11` in terms of the gluing. -/
lemma p1kd4_rep11 (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 ≠ 0) (v : p1hzL x) (ζ : Form E2 sphere3) :
    (p1hzR11 F h x h₁ h₂).Rep v ζ ↔
      (∀ y : sphere3.S, (p1htDi (X := sphere3) (p1hhC11 D.A x.1.1.1 x.1.1.2)
          (p1cgGl11 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.1 x.1.1.2) y).comp (ζ y) ∈
          sphere3.antiLinearForms jStd
          (p1cgGl11 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.1 x.1.1.2 y) y) ∧
        IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
          (p1byB11 (p1bvC_isUnit (ntKEta C x.1.2)) (p1kd_mem₁ x h₁) (p1kd_mem₂ x h₂)
            fun y : sphere3.S => (p1htDi (X := sphere3) (p1hhC11 D.A x.1.1.1 x.1.1.2)
            (p1cgGl11 (p1byU (ntKEta C x.1.2)) stdCutoff x.1.1.1 x.1.1.2) y).comp (ζ y))
            (p1hzRd x v).1 := by
  rw [p1kd_R11 F h x h₁ h₂ v ζ]
  unfold p1kdG11
  rw [p1kb_id]
  refine and_congr (forall_congr' fun y => ?_) (iff_of_eq (congrArg (fun ξ : Form E2 sphere3 =>
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (p1byB11 (p1bvC_isUnit (ntKEta C x.1.2)) (p1kd_mem₁ x h₁) (p1kd_mem₂ x h₂) ξ)
        (p1hzRd x v).1) (p1hz_Di_id (X := sphere3) _ _)))
  rw [p1Mob_std]

lemma p1kd4_BH11 (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 ≠ 0) (Φ : Form E2 chain3.X) :
    p1byB11 (p1bvC_isUnit (ntKEta C x.1.2)) (p1kd_mem₁ x h₁) (p1kd_mem₂ x h₂)
      (p1byH11 (p1bvC_isUnit (ntKEta C x.1.2)) (p1kd_mem₁ x h₁) (p1kd_mem₂ x h₂) Φ) =
      Φ - p1byTau (p1bcCL C 0 x.1).1 Φ := by
  have e₁ : (p1bcCL C 0 x.1).1 p1ccrMG = x.1.1.1 := rfl
  have e₂ : (p1bcCL C 0 x.1).1 p1ccrGG = x.1.1.2 := rfl
  rw [p1by_BH11, p1byTau, e₁, e₂, if_neg h₁, if_neg h₂, sub_sub]

/-- Type `01`. -/
lemma p1kd4_out01 (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 ≠ 0) (v : p1hzL x) (ζ : Form E2 twoSpheres)
    (hv : (p1hzR01 F h x h₁ h₂).Rep v ζ) :
    p1kd4QO C D x.1.1 (ntKEta C x.1.2) (p1hzRd x v) (p1hhObj01 h x h₂) ζ := by
  have hM := p1hz_map01 (D := D) F x
  obtain ⟨k1, k2⟩ := (p1kd4_rep01 F h x h₁ h₂ v ζ).1 hv
  obtain ⟨m1, G, m2, m3⟩ := p1kd4_glu_out (p1kd4Q01 F x h₁ h₂).HB (p1hhC01 D.A x.1.1.2)
    (hh := fun Φ => p1byTwo (p1byCmp 0 Φ) (p1byRot (p1bucPf x.1.1.2
      (p1cgW2 (p1byU (ntKEta C x.1.2))) (p1byPull1 Φ)))) (p1kd4_H01 F x h₁ h₂)
    (p1kd4_B01 F x h₁ h₂) k1 k2
  refine ⟨fun y => ?_, fun hs => ⟨fun _ h' => absurd h' h₂, fun _ _ => ⟨p1kd4_adm01 x h₂, G, m2, ?_⟩,
    fun h' => absurd h₁ h', fun h' => absurd h₁ h'⟩⟩
  · have := m1 y
    rw [congrFun hM y] at this; exact this
  · exact p1kd4_id_out (X := p1NDomM _ (p1kd4_adm01 x h₂)) (ζ₀ := ζ) rfl HEq.rfl
      (heq_of_eq hM.symm) m3

/-- Type `10`. -/
lemma p1kd4_out10 (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 = 0) (v : p1hzL x) (ζ : Form E2 twoSpheres)
    (hv : (p1hzR10 F h x h₁ h₂).Rep v ζ) :
    p1kd4QO C D x.1.1 (ntKEta C x.1.2) (p1hzRd x v) (p1hhObj10 h x h₁) ζ := by
  have hM := p1hz_map10 (D := D) F x
  obtain ⟨k1, k2⟩ := (p1kd4_rep10 F h x h₁ h₂ v ζ).1 hv
  obtain ⟨m1, G, m2, m3⟩ := p1kd4_glu_out (p1kd4Q10 F x h₁ h₂).HB (p1hhC10 D.A x.1.1.1)
    (hh := fun Φ => p1bucGf x.1.1.1 (p1byU (ntKEta C x.1.2)) Φ) (p1kd4_H10 F x h₁ h₂)
    (p1kd4_B10 F x h₁ h₂) k1 k2
  refine ⟨fun y => ?_, fun hs => ⟨fun h' => absurd h' h₁, fun h' => absurd h' h₁,
    fun _ _ => ⟨p1kd4_adm10 x h₁, G, m2, ?_⟩, fun _ h' => absurd h₂ h'⟩⟩
  · have := m1 y
    rw [congrFun hM y] at this; exact this
  · exact p1kd4_id_out (X := p1NDomM _ (p1kd4_adm10 x h₁)) (ζ₀ := ζ) rfl HEq.rfl
      (heq_of_eq hM.symm) m3

/-- Type `11`. -/
lemma p1kd4_out11 (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 ≠ 0) (v : p1hzL x) (ζ : Form E2 sphere3)
    (hv : (p1hzR11 F h x h₁ h₂).Rep v ζ) :
    p1kd4QO C D x.1.1 (ntKEta C x.1.2) (p1hzRd x v) (p1hhObj11 h x h₁ h₂) ζ := by
  have hM := p1hz_map11 (D := D) F x
  obtain ⟨k1, k2⟩ := (p1kd4_rep11 F h x h₁ h₂ v ζ).1 hv
  obtain ⟨m1, G, m2, m3⟩ := p1kd4_glu_out (X := sphere3) (p1by_HB11 (p1bvC_isUnit (ntKEta C x.1.2))
    (p1kd_mem₁ x h₁) (p1kd_mem₂ x h₂)) (p1hhC11 D.A x.1.1.1 x.1.1.2)
    (hh := fun Φ => p1bucGl x.1.1.1 x.1.1.2 (p1byU (ntKEta C x.1.2)) Φ) (fun Φ => p1buc8_H11 _ _ _ Φ)
    (fun g hg => p1buc14_antiB11 _ _ _ hg) k1 k2
  refine ⟨fun y => ?_, fun hs => ⟨fun h' => absurd h' h₁, fun h' => absurd h' h₁,
    fun _ h' => absurd h' h₂, fun _ _ => ⟨p1kd4_inj11 x h₁ h₂, G, m2, ?_⟩⟩⟩
  · have := m1 y
    rw [congrFun hM y] at this; exact this
  · exact p1kd4_id_out (X := p1nmSph _ (p1kd4_inj11 x h₁ h₂)) (ζ₀ := ζ) rfl HEq.rfl
      (heq_of_eq hM.symm) m3

/-- Type `00`, the converse. -/
lemma p1kd4_in00 (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 = 0) (w : (ntFib C) 0) (v : p1hzL x)
    (ζ : Form E2 chain3.X) (hw : p1hzRd x v = p1b3Rho C (p1bcCL C 0 x.1).1 0 w)
    (H : p1kd4QI C D x.1.1 (ntKEta C x.1.2) w (p1hhObj00 h x) ζ) :
    (p1hzR00 F h x h₁ h₂).Rep v ζ := by
  have hU := p1hz_U F x
  obtain ⟨m1, hs, HI⟩ := H
  obtain ⟨G, m2, m3⟩ := HI.t00 h₁ h₂
  have m4 := p1kd4_id_in (X := chain3Dom D.lab) (ζ₀ := ζ) rfl HEq.rfl (heq_of_eq (by
    funext y
    change p1Mob (D.A.c y) (p1hhU C x.1.2 y) = _
    rw [hU])) m3
  have ha : (p1bcCL C 0 x.1).1 = 0 := by
    funext i
    rcases p1bw9_fin2 i with rfl | rfl
    · exact h₁
    · exact h₂
  have hw' : p1hzRd x v = w := by rw [hw, ha, p1b3Rho_zero]
  have k := p1kd4_zero_in F.hL D.A.c (p1kd4_unit F x) (ζ := ζ) (fun y => by
    have := m1 y
    rw [hU]; exact this) m2 m4
  rw [← hw'] at k
  exact k

/-- Type `01`, the converse. -/
lemma p1kd4_in01 (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 ≠ 0) (w : (ntFib C) 0) (v : p1hzL x)
    (ζ : Form E2 twoSpheres) (hw : p1hzRd x v = p1b3Rho C (p1bcCL C 0 x.1).1 0 w)
    (H : p1kd4QI C D x.1.1 (ntKEta C x.1.2) w (p1hhObj01 h x h₂) ζ) :
    (p1hzR01 F h x h₁ h₂).Rep v ζ := by
  have hM := p1hz_map01 (D := D) F x
  obtain ⟨m1, hs, HI⟩ := H
  obtain ⟨hm, G, m2, m3⟩ := HI.t01 h₁ h₂
  have m4 := p1kd4_id_in (X := p1NDomM _ hm) (ζ₀ := ζ) rfl HEq.rfl
    (heq_of_eq hM.symm) m3
  refine (p1kd4_rep01 F h x h₁ h₂ v ζ).2 ?_
  rw [hw]
  exact p1kd4_glu_in (p1kd4Q01 F x h₁ h₂).BH (p1hhC01 D.A x.1.1.2)
    (hh := fun Φ => p1byTwo (p1byCmp 0 Φ) (p1byRot (p1bucPf x.1.1.2
      (p1cgW2 (p1byU (ntKEta C x.1.2))) (p1byPull1 Φ)))) (p1kd4_H01 F x h₁ h₂)
    F.h1 (p1hz_data F x).2.1 (p1hz_half x) (fun y => by
      rw [congrFun hM y]; exact m1 y) m2 m4

/-- Type `10`, the converse. -/
lemma p1kd4_in10 (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 = 0) (w : (ntFib C) 0) (v : p1hzL x)
    (ζ : Form E2 twoSpheres) (hw : p1hzRd x v = p1b3Rho C (p1bcCL C 0 x.1).1 0 w)
    (H : p1kd4QI C D x.1.1 (ntKEta C x.1.2) w (p1hhObj10 h x h₁) ζ) :
    (p1hzR10 F h x h₁ h₂).Rep v ζ := by
  have hM := p1hz_map10 (D := D) F x
  obtain ⟨m1, hs, HI⟩ := H
  obtain ⟨hm, G, m2, m3⟩ := HI.t10 h₁ h₂
  have m4 := p1kd4_id_in (X := p1NDomM _ hm) (ζ₀ := ζ) rfl HEq.rfl
    (heq_of_eq hM.symm) m3
  refine (p1kd4_rep10 F h x h₁ h₂ v ζ).2 ?_
  rw [hw]
  exact p1kd4_glu_in (p1kd4Q10 F x h₁ h₂).BH (p1hhC10 D.A x.1.1.1)
    (hh := fun Φ => p1bucGf x.1.1.1 (p1byU (ntKEta C x.1.2)) Φ) (p1kd4_H10 F x h₁ h₂)
    F.h1 (p1hz_data F x).2.1 (p1hz_half x) (fun y => by
      rw [congrFun hM y]; exact m1 y) m2 m4

/-- Type `11`, the converse. -/
lemma p1kd4_in11 (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 ≠ 0) (w : (ntFib C) 0) (v : p1hzL x)
    (ζ : Form E2 sphere3) (hw : p1hzRd x v = p1b3Rho C (p1bcCL C 0 x.1).1 0 w)
    (H : p1kd4QI C D x.1.1 (ntKEta C x.1.2) w (p1hhObj11 h x h₁ h₂) ζ) :
    (p1hzR11 F h x h₁ h₂).Rep v ζ := by
  have hM := p1hz_map11 (D := D) F x
  obtain ⟨m1, hs, HI⟩ := H
  obtain ⟨hm, G, m2, m3⟩ := HI.t11 h₁ h₂
  have m4 := p1kd4_id_in (X := p1nmSph _ hm) (ζ₀ := ζ) rfl HEq.rfl
    (heq_of_eq hM.symm) m3
  refine (p1kd4_rep11 F h x h₁ h₂ v ζ).2 ?_
  rw [hw]
  exact p1kd4_glu_in (X := sphere3) (p1kd4_BH11 x h₁ h₂) (p1hhC11 D.A x.1.1.1 x.1.1.2)
    (hh := fun Φ => p1bucGl x.1.1.1 x.1.1.2 (p1byU (ntKEta C x.1.2)) Φ) (fun Φ => p1buc8_H11 _ _ _ Φ)
    F.h1 (p1hz_data F x).2.1 (p1hz_half x) (fun y => by
      rw [congrFun hM y]; exact m1 y) m2 m4

section On

variable {L : Type 1} [Zero L] {g : L} {J : L → L}

/-- A realisation of type `00` read on the object with the slice points. -/
lemma p1kd4_on00 (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 = 0) {u : chain3.X.S → S2}
    (e : u = D.A.act (p1hhU C x.1.2)) (P : P1htReal L g J chain3.X u)
    {Q : ∀ γ : StableMap omS2 5 3 (C.δ 0), L → Form E2 γ.dom → Prop} :
    ((∀ v ζ, P.Rep v ζ → Q (p1hhObj00 h x) v ζ) → ∀ v ζ,
      (p1hzObj (p1hhObj5_of_00 h x h₁ h₂) (p1hzOn00 h x (p1hzMap e P))).Rep v ζ →
        Q (p1hhObj5 h x) v ζ) ∧
    ((∀ v ζ, Q (p1hhObj00 h x) v ζ → P.Rep v ζ) → ∀ v ζ, Q (p1hhObj5 h x) v ζ →
      (p1hzObj (p1hhObj5_of_00 h x h₁ h₂) (p1hzOn00 h x (p1hzMap e P))).Rep v ζ) := by
  subst e
  exact ⟨fun H => p1kd4_obj_out _ (p1hzOn00 h x P) H,
    fun H => p1kd4_obj_in _ (p1hzOn00 h x P) H⟩

/-- A realisation of type `01` read on the object with the slice points. -/
lemma p1kd4_on01 (h₁ : x.1.1.1 = 0) (h₂ : x.1.1.2 ≠ 0) {u : twoSpheres.S → S2}
    (e : u = p1hhMap01 D.A stdCutoff x.1.1.2 (p1hhU C x.1.2)) (P : P1htReal L g J twoSpheres u)
    {Q : ∀ γ : StableMap omS2 5 3 (C.δ 0), L → Form E2 γ.dom → Prop} :
    ((∀ v ζ, P.Rep v ζ → Q (p1hhObj01 h x h₂) v ζ) → ∀ v ζ,
      (p1hzObj (p1hhObj5_of_01 h x h₁ h₂) (p1hzOn01 h x h₂ (p1hzMap e P))).Rep v ζ →
        Q (p1hhObj5 h x) v ζ) ∧
    ((∀ v ζ, Q (p1hhObj01 h x h₂) v ζ → P.Rep v ζ) → ∀ v ζ, Q (p1hhObj5 h x) v ζ →
      (p1hzObj (p1hhObj5_of_01 h x h₁ h₂) (p1hzOn01 h x h₂ (p1hzMap e P))).Rep v ζ) := by
  subst e
  exact ⟨fun H => p1kd4_obj_out _ (p1hzOn01 h x h₂ P) H,
    fun H => p1kd4_obj_in _ (p1hzOn01 h x h₂ P) H⟩

/-- A realisation of type `10` read on the object with the slice points. -/
lemma p1kd4_on10 (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 = 0) {u : twoSpheres.S → S2}
    (e : u = p1hhMap10 D.A stdCutoff x.1.1.1 (p1hhU C x.1.2)) (P : P1htReal L g J twoSpheres u)
    {Q : ∀ γ : StableMap omS2 5 3 (C.δ 0), L → Form E2 γ.dom → Prop} :
    ((∀ v ζ, P.Rep v ζ → Q (p1hhObj10 h x h₁) v ζ) → ∀ v ζ,
      (p1hzObj (p1hhObj5_of_10 h x h₁ h₂) (p1hzOn10 h x h₁ (p1hzMap e P))).Rep v ζ →
        Q (p1hhObj5 h x) v ζ) ∧
    ((∀ v ζ, Q (p1hhObj10 h x h₁) v ζ → P.Rep v ζ) → ∀ v ζ, Q (p1hhObj5 h x) v ζ →
      (p1hzObj (p1hhObj5_of_10 h x h₁ h₂) (p1hzOn10 h x h₁ (p1hzMap e P))).Rep v ζ) := by
  subst e
  exact ⟨fun H => p1kd4_obj_out _ (p1hzOn10 h x h₁ P) H,
    fun H => p1kd4_obj_in _ (p1hzOn10 h x h₁ P) H⟩

/-- A realisation of type `11` read on the object with the slice points. -/
lemma p1kd4_on11 (h₁ : x.1.1.1 ≠ 0) (h₂ : x.1.1.2 ≠ 0) {u : sphere3.S → S2}
    (e : u = p1hhMap11 D.A stdCutoff x.1.1.1 x.1.1.2 (p1hhU C x.1.2)) (P : P1htReal L g J sphere3 u)
    {Q : ∀ γ : StableMap omS2 5 3 (C.δ 0), L → Form E2 γ.dom → Prop} :
    ((∀ v ζ, P.Rep v ζ → Q (p1hhObj11 h x h₁ h₂) v ζ) → ∀ v ζ,
      (p1hzObj (p1hhObj5_of_11 h x h₁ h₂) (p1hzOn11 h x h₁ h₂ (p1hzMap e P))).Rep v ζ →
        Q (p1hhObj5 h x) v ζ) ∧
    ((∀ v ζ, Q (p1hhObj11 h x h₁ h₂) v ζ → P.Rep v ζ) → ∀ v ζ, Q (p1hhObj5 h x) v ζ →
      (p1hzObj (p1hhObj5_of_11 h x h₁ h₂) (p1hzOn11 h x h₁ h₂ (p1hzMap e P))).Rep v ζ) := by
  subst e
  exact ⟨fun H => p1kd4_obj_out _ (p1hzOn11 h x h₁ h₂ P) H,
    fun H => p1kd4_obj_in _ (p1hzOn11 h x h₁ h₂ P) H⟩

end On

/-- **The forms of the object with the slice points.** -/
lemma p1kd4_out5 (v : p1hzL x) (ζ : Form E2 (p1hhObj5 h x).dom) (hv5 : (p1hzAt5 F h x).Rep v ζ) :
    p1kd4QO C D x.1.1 (ntKEta C x.1.2) (p1hzRd x v) (p1hhObj5 h x) ζ := by
  by_cases h₁ : x.1.1.1 = 0
  · by_cases h₂ : x.1.1.2 = 0
    · have e : p1hzAt5 F h x = p1hzAt00 F h x h₁ h₂ := by rw [p1hzAt5, dif_pos h₁, dif_pos h₂]
      rw [e] at hv5
      exact (p1kd4_on00 h x h₁ h₂ (p1hz_map00 F x) (p1hzR00 F h x h₁ h₂) (Q := fun γ v ζ =>
        p1kd4QO C D x.1.1 (ntKEta C x.1.2) (p1hzRd x v) γ ζ)).1
          (p1kd4_out00 F h x h₁ h₂) v ζ hv5
    · have e : p1hzAt5 F h x = p1hzAt01 F h x h₁ h₂ := by rw [p1hzAt5, dif_pos h₁, dif_neg h₂]
      rw [e] at hv5
      exact (p1kd4_on01 h x h₁ h₂ (p1hz_map01 F x) (p1hzR01 F h x h₁ h₂) (Q := fun γ v ζ =>
        p1kd4QO C D x.1.1 (ntKEta C x.1.2) (p1hzRd x v) γ ζ)).1
          (p1kd4_out01 F h x h₁ h₂) v ζ hv5
  · by_cases h₂ : x.1.1.2 = 0
    · have e : p1hzAt5 F h x = p1hzAt10 F h x h₁ h₂ := by rw [p1hzAt5, dif_neg h₁, dif_pos h₂]
      rw [e] at hv5
      exact (p1kd4_on10 h x h₁ h₂ (p1hz_map10 F x) (p1hzR10 F h x h₁ h₂) (Q := fun γ v ζ =>
        p1kd4QO C D x.1.1 (ntKEta C x.1.2) (p1hzRd x v) γ ζ)).1
          (p1kd4_out10 F h x h₁ h₂) v ζ hv5
    · have e : p1hzAt5 F h x = p1hzAt11 F h x h₁ h₂ := by rw [p1hzAt5, dif_neg h₁, dif_neg h₂]
      rw [e] at hv5
      exact (p1kd4_on11 h x h₁ h₂ (p1hz_map11 F x) (p1hzR11 F h x h₁ h₂) (Q := fun γ v ζ =>
        p1kd4QO C D x.1.1 (ntKEta C x.1.2) (p1hzRd x v) γ ζ)).1
          (p1kd4_out11 F h x h₁ h₂) v ζ hv5

/-- **The form represented by a vector of the fibre**: it is anti-linear along the map of the
object, and in the normal form it is `dM ∘ h_a(Γ F)` with `F` represented by the vector. -/
theorem p1kd4_out (v : p1hzL x) (ζ : Form E2 (p1hhObj h x).dom) (hv : (p1hzAt F h x).Rep v ζ) :
    (∀ y, ζ y ∈ (p1hhObj h x).dom.antiLinearForms jStd ((p1hhObj h x).u y) y) ∧
      P1kdOut C D.A D.lab x.1.1 (ntKEta C x.1.2) (p1hzRd x v) (p1hhObj h x) ζ :=
  have key := p1kd4_out5 F h x v ζ hv
  ⟨key.1, key.2 _⟩

/-- **The converse**: the vector `ρ_a w` represents the form which is `dM ∘ h_a(Γ F)` in the normal
form, with `F` represented by `w`. -/
theorem p1kd4_in (w : (ntFib C) 0) (v : p1hzL x) (ζ : Form E2 (p1hhObj h x).dom)
    (hw : p1hzRd x v = p1b3Rho C (p1bcCL C 0 x.1).1 0 w)
    (k1 : ∀ y, ζ y ∈ (p1hhObj h x).dom.antiLinearForms jStd ((p1hhObj h x).u y) y)
    (k2 : P1kdInt C D.A D.lab x.1.1 (ntKEta C x.1.2) w (p1hhObj h x) ζ) :
    (p1hzAt F h x).Rep v ζ := by
  change (p1hzAt5 F h x).Rep v ζ
  by_cases h₁ : x.1.1.1 = 0
  · by_cases h₂ : x.1.1.2 = 0
    · have e : p1hzAt5 F h x = p1hzAt00 F h x h₁ h₂ := by rw [p1hzAt5, dif_pos h₁, dif_pos h₂]
      rw [e]
      exact (p1kd4_on00 h x h₁ h₂ (p1hz_map00 F x) (p1hzR00 F h x h₁ h₂) (Q := fun γ v ζ =>
        (p1hzRd x v = p1b3Rho C (p1bcCL C 0 x.1).1 0 w) ∧
          p1kd4QI C D x.1.1 (ntKEta C x.1.2) w γ ζ)).2
          (fun v ζ h' => p1kd4_in00 F h x h₁ h₂ w v ζ h'.1 h'.2) v ζ
          ⟨hw, k1, _, k2⟩
    · have e : p1hzAt5 F h x = p1hzAt01 F h x h₁ h₂ := by rw [p1hzAt5, dif_pos h₁, dif_neg h₂]
      rw [e]
      exact (p1kd4_on01 h x h₁ h₂ (p1hz_map01 F x) (p1hzR01 F h x h₁ h₂) (Q := fun γ v ζ =>
        (p1hzRd x v = p1b3Rho C (p1bcCL C 0 x.1).1 0 w) ∧
          p1kd4QI C D x.1.1 (ntKEta C x.1.2) w γ ζ)).2
          (fun v ζ h' => p1kd4_in01 F h x h₁ h₂ w v ζ h'.1 h'.2) v ζ
          ⟨hw, k1, _, k2⟩
  · by_cases h₂ : x.1.1.2 = 0
    · have e : p1hzAt5 F h x = p1hzAt10 F h x h₁ h₂ := by rw [p1hzAt5, dif_neg h₁, dif_pos h₂]
      rw [e]
      exact (p1kd4_on10 h x h₁ h₂ (p1hz_map10 F x) (p1hzR10 F h x h₁ h₂) (Q := fun γ v ζ =>
        (p1hzRd x v = p1b3Rho C (p1bcCL C 0 x.1).1 0 w) ∧
          p1kd4QI C D x.1.1 (ntKEta C x.1.2) w γ ζ)).2
          (fun v ζ h' => p1kd4_in10 F h x h₁ h₂ w v ζ h'.1 h'.2) v ζ
          ⟨hw, k1, _, k2⟩
    · have e : p1hzAt5 F h x = p1hzAt11 F h x h₁ h₂ := by rw [p1hzAt5, dif_neg h₁, dif_neg h₂]
      rw [e]
      exact (p1kd4_on11 h x h₁ h₂ (p1hz_map11 F x) (p1hzR11 F h x h₁ h₂) (Q := fun γ v ζ =>
        (p1hzRd x v = p1b3Rho C (p1bcCL C 0 x.1).1 0 w) ∧
          p1kd4QI C D x.1.1 (ntKEta C x.1.2) w γ ζ)).2
          (fun v ζ h' => p1kd4_in11 F h x h₁ h₂ w v ζ h'.1 h'.2) v ζ
          ⟨hw, k1, _, k2⟩

end Chart

end GWMemoir
