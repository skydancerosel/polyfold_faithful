import GWMemoir.P1Ka2

/-!
# The forms represented by the fibres of a chart at a twisted nodal centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing) and
Lemma 3.17, for the realisation `GWMemoir.p1htAt` of the fibres over the chart `p1hfUnif`.

A vector `w` of the fibre represents a form `ζ` on the object over `(a, η)` when `ζ`, read on the
normal form of the object, is `dM_A ∘ (Γ F)` for `a = 0` and `dM_{C_a} ∘ (Γ F)_a` for `a ≠ 0`, with
a pair `F` of forms at the centre represented by `w`.

* `P1kaOut`, `P1kaInt`: this relation, along one and along every isomorphism with the normal form;
* `p1ka3_zero_out`, `p1ka3_zero_in`, `p1ka3_ne_out`, `p1ka3_ne_in`: the two directions on the models;
* **`p1ka3_out`**, **`p1ka3_in`**: the two directions at the points of the chart.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. The relation -/

section Rel

variable (C : NTChart sphTree2 ntCentre2)

set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- **A form on an object is represented by `w`**, along an isomorphism with the normal form with the
labels `l`. -/
structure P1kaOut (T : P1hdTw twoSpheres) (l : Fin 3 → Fin 3) (a : ℂ) (η : Section E2 twoSpheres)
    (w : (ntFib C) 0) {d : ℝ} (α : StableMap omS2 3 3 d) (ζ : Form E2 α.dom) : Prop where
  zero : a = 0 → ∃ (hz : P1NMarkAdm fun i => p1ncZ (l i)) (F : Form E2 twoSpheres),
    IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) ∧
    repC (F : Form E2 sphTree2.X) w.1 ∧
      P1hnOut (p1NDomM _ hz) T.c (p1bxPre η) α (p1bucOm η F) ζ
  ne : a ≠ 0 → ∃ (hQ : Injective fun i => p1ncQ a (l i)) (F : Form E2 twoSpheres),
    IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) ∧
    repC (F : Form E2 sphTree2.X) w.1 ∧
      P1hnOut (p1nmSph _ hQ) (p1hfC T a) (p1NGl stdCutoff a (p1bxPre η)) α
        (p1bucPf a (p1bxPre η) (p1bucOm η F)) ζ

/-- The same along every isomorphism with the normal form. -/
structure P1kaInt (T : P1hdTw twoSpheres) (l : Fin 3 → Fin 3) (a : ℂ) (η : Section E2 twoSpheres)
    (w : (ntFib C) 0) {d : ℝ} (α : StableMap omS2 3 3 d) (ζ : Form E2 α.dom) : Prop where
  zero : a = 0 → ∃ (hz : P1NMarkAdm fun i => p1ncZ (l i)) (F : Form E2 twoSpheres),
    repC (F : Form E2 sphTree2.X) w.1 ∧
      P1hnInt (p1NDomM _ hz) T.c (p1bxPre η) α (p1bucOm η F) ζ
  ne : a ≠ 0 → ∃ (hQ : Injective fun i => p1ncQ a (l i)) (F : Form E2 twoSpheres),
    repC (F : Form E2 sphTree2.X) w.1 ∧
      P1hnInt (p1nmSph _ hQ) (p1hfC T a) (p1NGl stdCutoff a (p1bxPre η)) α
        (p1bucPf a (p1bxPre η) (p1bucOm η F)) ζ

end Rel

/-! ## 2. The models -/

section Alg

variable {m : ℕ} {X : NodalSurface m} {c : X.S → p1Conf3} {u : X.S → S2} {y : X.S}

/-- `dM ∘ dM⁻¹ = 1`. -/
lemma p1ka3_d_Di (K : E2 →L[ℝ] E2) :
    ((p1MobAut (c y)).d (u y)).comp ((p1htDi c u y).comp K) = K :=
  ContinuousLinearMap.ext fun v => p1ht_d_Di c u y (K v)

/-- `dM⁻¹ ∘ dM = 1`. -/
lemma p1ka3_Di_d (K : E2 →L[ℝ] E2) :
    (p1htDi c u y).comp (((p1MobAut (c y)).d (u y)).comp K) = K :=
  ContinuousLinearMap.ext fun v => p1htDi_d c u y (K v)

/-- `dM_{A(y)}⁻¹` reflects anti-linear forms. -/
lemma p1ka3_anti_of_Di {ζ : E2 →L[ℝ] E2}
    (h : (p1htDi c u y).comp ζ ∈ X.antiLinearForms jStd (u y) y) :
    ζ ∈ X.antiLinearForms jStd (p1Mob (c y) (u y)) y := by
  rw [NodalSurface.mem_antiLinearForms] at h ⊢
  intro v
  have h1 := h v
  have h2 := congrArg (fun T : E2 →L[ℝ] E2 => T (p1htDi c u y (ζ v)))
    (p1bz10_d_J (p1MobAut (c y)) (u y))
  have h3 : (p1MobAut (c y)).d (u y) (jStd.J (u y) (p1htDi c u y (ζ v))) =
      jStd.J (p1Mob (c y) (u y)) ((p1MobAut (c y)).d (u y) (p1htDi c u y (ζ v))) := h2
  have h4 : jStd.J (u y) (p1htDi c u y (ζ v)) = -(p1htDi c u y (ζ (X.j.J y v))) := h1
  rw [p1ht_d_Di, h4, map_neg, p1ht_d_Di] at h3
  exact h3.symm

end Alg

section Zero

variable {C : NTChart sphTree2 ntCentre2} (hL : C.L = p1NLoc) (A : P1hdTw twoSpheres)
  (η : Section E2 twoSpheres)

set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

include hL in
/-- The transport at the points of the two spheres. -/
lemma p1ka3_om (F : Form E2 twoSpheres) (y : S2 ⊕ S2) :
    (p1bucOm η F y : E2 →L[ℝ] E2) =
    (C.L.transport jStd (ntCentre2.fold y) (η y)).comp (F y) := by
  have key1 : ∀ (L : LocalAddition E2 S2) (_ : L = p1NLoc) (z y : S2) (_ : y = z) (u : E2),
      p1bu1M η z u = L.transport jStd y (η (Sum.inl z)) u := by
    rintro _ rfl z _ rfl u
    rfl
  have key2 : ∀ (L : LocalAddition E2 S2) (_ : L = p1NLoc) (w y : S2) (_ : y = pt 2) (u : E2),
      p1bxKM η w u = L.transport jStd y (η (Sum.inr w)) u := by
    rintro _ rfl w _ rfl u
    rw [p1bx19_KM]
  rcases y with z | w
  · exact ContinuousLinearMap.ext fun v => key1 C.L hL z _ (ntg4_fold_inl z) (F (Sum.inl z) v)
  · exact ContinuousLinearMap.ext fun v => key2 C.L hL w _ (ntg4_fold_inr w) (F (Sum.inr w) v)

include hL in
lemma p1ka3_exp : ntExp ntCentre2 C.L η = p1bxPre η := (ntbg_exp_two C η).trans (by rw [hL])

variable (hun : ∀ z : sphTree2.X.S, IsUnit (C.L.transport jStd (ntCentre2.fold z) (η z)))

/-- `Γ⁻¹ ∘ ζ` is anti-linear along `(id, e₂)` for `ζ` anti-linear along `exp(η)`. -/
lemma p1ka3_inv_anti (hun : ∀ z : sphTree2.X.S, IsUnit (C.L.transport jStd (ntCentre2.fold z) (η z)))
    {ζ : Form E2 sphTree2.X}
    (hz : ∀ z, ζ z ∈ sphTree2.X.antiLinearForms jStd (ntExp ntCentre2 C.L η z) z) :
    IsAntiOff jStd sphTree2.X ntCentre2.fold (fun z =>
      (Ring.inverse (C.L.transport jStd (ntCentre2.fold z) (η z))).comp (ζ z) :
        Form E2 sphTree2.X) := by
  intro z _
  refine (NodalSurface.mem_antiLinearForms _ _).2 fun v => ?_
  set G : E2 →L[ℝ] E2 := C.L.transport jStd (ntCentre2.fold z) (η z) with hG
  have k3 : ∀ w : E2, G (Ring.inverse G w) = w := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (Ring.mul_inverse_cancel _ (hun z))
  have k4 : ∀ w : E2, Ring.inverse G (G w) = w := fun w =>
    congrArg (fun T : E2 →L[ℝ] E2 => T w) (Ring.inverse_mul_cancel _ (hun z))
  have k1 := (NodalSurface.mem_antiLinearForms _ _).1 (hz z) v
  have k2 : G (jStd.J (ntCentre2.fold z) (Ring.inverse G (ζ z v))) =
      jStd.J (ntExp ntCentre2 C.L η z) (G (Ring.inverse G (ζ z v))) :=
    congrArg (fun T : E2 →L[ℝ] E2 => T (Ring.inverse G (ζ z v)))
      (C.L.transport_comp_J jStd (ntCentre2.fold z) (η z))
  rw [k3, k1] at k2
  have k6 := congrArg (fun u : E2 => (Ring.inverse G : E2 →L[ℝ] E2) u) k2
  beta_reduce at k6
  rw [k4, map_neg] at k6
  exact k6

include hL hun in
/-- **A represented form over `a = 0`** is `dM_A ∘ Γ F`. -/
theorem p1ka3_zero_out {w : (ntFib C) 0} {ζ : Form E2 sphTree2.X}
    (h1 : ∀ y, (p1htDi (X := sphTree2.X) A.c (ntExp ntCentre2 C.L η) y).comp (ζ y) ∈
      sphTree2.X.antiLinearForms jStd (ntExp ntCentre2 C.L η y) y)
    (h2 : repC (fun y => (Ring.inverse (C.L.transport jStd (ntCentre2.fold y) (η y))).comp
      ((p1htDi (X := sphTree2.X) A.c (ntExp ntCentre2 C.L η) y).comp (ζ y))) w.1) :
    (∀ y, ζ y ∈ sphTree2.X.antiLinearForms jStd (p1Mob (A.c y) (p1bxPre η y)) y) ∧
      ∃ F : Form E2 twoSpheres,
        IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) ∧
        repC (F : Form E2 sphTree2.X) w.1 ∧
        ∀ y : S2 ⊕ S2, ζ y = ((p1MobAut (A.c y)).d (p1bxPre η y)).comp (p1bucOm η F y) := by
  have hE := p1ka3_exp hL η
  obtain ⟨F, hF⟩ : ∃ F : Form E2 sphTree2.X, F = fun y =>
      (Ring.inverse (C.L.transport jStd (ntCentre2.fold y) (η y))).comp
        ((p1htDi (X := sphTree2.X) A.c (ntExp ntCentre2 C.L η) y).comp (ζ y)) := ⟨_, rfl⟩
  have hFa : IsAntiOff jStd sphTree2.X ntCentre2.fold F := by
    rw [hF]; exact p1ka3_inv_anti η hun h1
  rw [← hF] at h2
  refine ⟨fun y => ?_, F, hFa, h2, fun y => ?_⟩
  · rw [← hE]; exact p1ka3_anti_of_Di (X := sphTree2.X) (h1 y)
  · have k : (C.L.transport jStd (ntCentre2.fold y) (η y)).comp (F y) =
        (p1htDi (X := sphTree2.X) A.c (ntExp ntCentre2 C.L η) y).comp (ζ y) := by
      rw [hF, ← ContinuousLinearMap.comp_assoc]
      exact (congrArg (fun T : E2 →L[ℝ] E2 => T.comp _)
        (Ring.mul_inverse_cancel _ (hun y))).trans (ContinuousLinearMap.id_comp _)
    refine Eq.trans ?_ (congrArg (fun T : E2 →L[ℝ] E2 =>
      ((p1MobAut (A.c y)).d (p1bxPre η y)).comp T)
        ((p1ka3_om (C := C) hL η F y).trans k).symm)
    rw [← hE]
    exact (p1ka3_d_Di (X := sphTree2.X) (c := A.c) (u := ntExp ntCentre2 C.L η) (y := y) (ζ y)).symm

include hL hun in
/-- The converse. -/
theorem p1ka3_zero_in {w : (ntFib C) 0} {ζ : Form E2 sphTree2.X}
    (h1 : ∀ y, ζ y ∈ sphTree2.X.antiLinearForms jStd (p1Mob (A.c y) (p1bxPre η y)) y)
    {F : Form E2 twoSpheres} (hF : repC (F : Form E2 sphTree2.X) w.1)
    (h2 : ∀ y : S2 ⊕ S2, ζ y = ((p1MobAut (A.c y)).d (p1bxPre η y)).comp (p1bucOm η F y)) :
    (∀ y, (p1htDi (X := sphTree2.X) A.c (ntExp ntCentre2 C.L η) y).comp (ζ y) ∈
      sphTree2.X.antiLinearForms jStd (ntExp ntCentre2 C.L η y) y) ∧
    repC (fun y => (Ring.inverse (C.L.transport jStd (ntCentre2.fold y) (η y))).comp
      ((p1htDi (X := sphTree2.X) A.c (ntExp ntCentre2 C.L η) y).comp (ζ y))) w.1 := by
  have hE := p1ka3_exp hL η
  refine ⟨fun y => p1htDi_anti (X := sphTree2.X) (by rw [hE]; exact h1 y), ?_⟩
  have e : (fun y => (Ring.inverse (C.L.transport jStd (ntCentre2.fold y) (η y))).comp
      ((p1htDi (X := sphTree2.X) A.c (ntExp ntCentre2 C.L η) y).comp (ζ y))) =
      (F : Form E2 sphTree2.X) := funext fun y => by
    have k1 : (p1htDi (X := sphTree2.X) A.c (ntExp ntCentre2 C.L η) y).comp (ζ y) =
        p1bucOm η F y := by
      rw [h2 y, hE]
      exact p1ka3_Di_d (X := sphTree2.X) (c := A.c) (u := p1bxPre η) (y := y) _
    have k2 := k1.trans (p1ka3_om (C := C) hL η F y)
    refine (congrArg (fun T : E2 →L[ℝ] E2 =>
      (Ring.inverse (C.L.transport jStd (ntCentre2.fold y) (η y))).comp T) k2).trans ?_
    rw [← ContinuousLinearMap.comp_assoc]
    exact (congrArg (fun T : E2 →L[ℝ] E2 => T.comp (F y))
      (Ring.inverse_mul_cancel _ (hun y))).trans (ContinuousLinearMap.id_comp _)
  rw [e]; exact hF

end Zero

section Glu

variable {C : NTChart sphTree2 ntCentre2} {a : ℂ} (ha : a ∈ t4kΛ) (A : P1hdTw twoSpheres)
  (η : Section E2 twoSpheres)

set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

local notation "TR" => p1bu1TrN ha η (p1bu1_hU η)

/-- The hat gluing of a pair is `p1bucPf`. -/
lemma p1ka3_H (F : Form E2 twoSpheres) :
    (TR).H F = p1bucPf a (p1bxPre η) (p1bucOm η F) := by
  rw [← p1buc6_WP ha.2 η F, p1bxWP, dif_pos ha]

/-- `M_a^* (dM⁻¹ ζ)` in the coordinates of the glued map. -/
lemma p1ka3_Pl (ζ : Form E2 sphere3) (z : S2) :
    p1bz12Pl η p1bxId a (fun y : S2 =>
      (p1htDi (X := sphere3) (p1htCc A a) (p1bz12U a η p1bxId) y).comp (ζ y)) z =
    (p1htDi (X := sphere3) (p1hfC A a) (p1bu1G a η) z).comp (zwPull (t4kM a) ζ z) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have e : (t4kM a).symm (t4kM a z) = z := (t4kM a).left_inv z
  refine (p1ht_Di_id η (a := a) (t4kM a z) _).trans ?_
  change p1htDi (X := sphere3) (p1htCc A a) (p1bz12U a η p1bxId) (t4kM a z) _ = _
  have k : p1htDi (X := sphere3) (p1htCc A a) (p1bz12U a η p1bxId) (t4kM a z) =
      p1htDi (X := sphere3) (p1hfC A a) (p1bu1G a η) z := by
    have key : ∀ (c c' : p1Conf3) (q q' : S2), c = c' → q = q' →
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobAut c).ψ (p1Mob c q) : E2 →L[ℝ] E2) =
          mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MobAut c').ψ (p1Mob c' q') := by
      rintro c _ q _ rfl rfl; rfl
    exact key _ _ _ _ (congrArg (p1hfC A a) e) (congrArg (p1bu1G a η) e)
  rw [k]; rfl

/-- **A represented form over `a ≠ 0`** is `dM_{C_a} ∘ (Γ F)_a`, after the change `M_a` of the
domain. -/
theorem p1ka3_ne_out {w : (ntFib C) 0} {ζ : Form E2 sphere3}
    (h1 : ∀ y : S2, (p1htDi (X := sphere3) (p1htCc A a) (p1bz12U a η p1bxId) y).comp (ζ y) ∈
      sphere3.antiLinearForms jStd (p1bz12U a η p1bxId y) y)
    (h2 : repC ((TR).B (p1bz12Pl η p1bxId a (fun y : S2 =>
      (p1htDi (X := sphere3) (p1htCc A a) (p1bz12U a η p1bxId) y).comp (ζ y))) :
        Form E2 sphTree2.X) w.1) :
    (∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd
      (p1Mob (p1htCc A a y) (p1bz12U a η p1bxId y)) y) ∧
      ∃ F : Form E2 twoSpheres,
        IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) ∧
        repC (F : Form E2 sphTree2.X) w.1 ∧
        ∀ z : S2, zwPull (t4kM a) ζ z = ((p1MobAut (p1hfC A a z)).d
          (p1NGl stdCutoff a (p1bxPre η) z)).comp (p1bucPf a (p1bxPre η) (p1bucOm η F) z) := by
  refine ⟨fun y => p1ka3_anti_of_Di (X := sphere3) (h1 y), _, p1bx_B_anti ha η (p1bu1_hU η)
    (fun z => p1ht_Pl_anti η h1 z), h2, fun z => ?_⟩
  rw [← p1ka3_H ha, (TR).HB ha _, p1ka3_Pl]
  exact (p1ka3_d_Di (X := sphere3) (c := p1hfC A a) (u := p1bu1G a η) (y := z) _).symm

/-- The converse, for the vector `ρ_a w`. -/
theorem p1ka3_ne_in (hs0 : ∀ o, C.A.s0 o = 1) (hs : ‖a‖ < ntSpA1 C) {w : (ntFib C) 0}
    {ζ : Form E2 sphere3}
    (h1 : ∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd
      (p1Mob (p1htCc A a y) (p1bz12U a η p1bxId y)) y)
    {F : Form E2 twoSpheres} (hF : repC (F : Form E2 sphTree2.X) w.1)
    (h2 : ∀ z : S2, zwPull (t4kM a) ζ z = ((p1MobAut (p1hfC A a z)).d
          (p1NGl stdCutoff a (p1bxPre η) z)).comp (p1bucPf a (p1bxPre η) (p1bucOm η F) z)) :
    (∀ y : S2, (p1htDi (X := sphere3) (p1htCc A a) (p1bz12U a η p1bxId) y).comp (ζ y) ∈
      sphere3.antiLinearForms jStd (p1bz12U a η p1bxId y) y) ∧
    repC ((TR).B (p1bz12Pl η p1bxId a (fun y : S2 =>
      (p1htDi (X := sphere3) (p1htCc A a) (p1bz12U a η p1bxId) y).comp (ζ y))) :
        Form E2 sphTree2.X) (p1b3Rho C (fun _ => a) 0 w).1 := by
  refine ⟨fun y => p1htDi_anti (X := sphere3) (h1 y), ?_⟩
  have e : p1bz12Pl η p1bxId a (fun y : S2 =>
      (p1htDi (X := sphere3) (p1htCc A a) (p1bz12U a η p1bxId) y).comp (ζ y)) = (TR).H F :=
    funext fun z : S2 => by
      rw [p1ka3_Pl, h2 z, p1ka3_H ha]
      exact p1ka3_Di_d (X := sphere3) (c := p1hfC A a) (u := p1bu1G a η) (y := z) _
  rw [e]
  exact p1bz11_BH_rep ha η (p1bu1_hU η) C hs0 hs hF

end Glu

/-! ## 3. At the points of the chart -/

section Eq

variable {L : Type 1} [Zero L] {g₀ : L} {J : L → L}

lemma p1ka3_mapEq {m : ℕ} {X : NodalSurface m} {u : X.S → S2} (P : P1htReal L g₀ J X u)
    {u' : X.S → S2} (h : u = u') (v : L) (ζ : Form E2 X) :
    (P.mapEq h).Rep v ζ ↔ P.Rep v ζ := by subst h; exact Iff.rfl

lemma p1ka3_objEq_out {m n : ℕ} {d : ℝ} {α α' : StableMap omS2 m n d}
    (P : P1htReal L g₀ J α.dom α.u) (h : α = α')
    {Q : ∀ β : StableMap omS2 m n d, L → Form E2 β.dom → Prop}
    (H : ∀ v ζ, P.Rep v ζ → Q α v ζ) : ∀ v ζ, (P.objEq h).Rep v ζ → Q α' v ζ := by
  subst h; exact H

lemma p1ka3_objEq_in {m n : ℕ} {d : ℝ} {α α' : StableMap omS2 m n d}
    (P : P1htReal L g₀ J α.dom α.u) (h : α = α')
    {Q : ∀ β : StableMap omS2 m n d, L → Form E2 β.dom → Prop}
    (H : ∀ v ζ, Q α v ζ → P.Rep v ζ) : ∀ v ζ, Q α' v ζ → (P.objEq h).Rep v ζ := by
  subst h; exact H

end Eq

section Chart

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {D : P1hfDat}
  (F : P1htFit (A := A) δ D.r) (hO : P1hfOK hA δ h0 hmono hD D)

local notation "OO" => p1hfO hA δ h0 hmono hD hG hσ hδ0 isCutoff_stdCutoff D
local notation "ηη" => p1NEta hA δ h0 hmono hD

/-- The nodal domain of the chart with the labels in the normal form. -/
lemma p1ka3_iso0 (s : Fin 3) : ∃ (hz : P1NMarkAdm fun i => p1ncZ (p1ncLN s i))
    (f : (p1NDomM _ hz).Iso (p1NDom0 s)), ∀ y, f.φ y = y := by
  have hz := p1ncZ_adm (p1ncLN_surj s)
  exact ⟨hz, ⟨Diffeomorph.refl _ _ _, (NodalSurface.Iso.refl (p1NDomM _ hz)).holo,
    fun i => p1ncLN_lab s i, (NodalSurface.Iso.refl (p1NDomM _ hz)).nodes⟩, fun _ => rfl⟩

/-- The pull-back along the isomorphism with the normal form over `a = 0`. -/
lemma p1ka3_pull0 {s : Fin 3} {hz : P1NMarkAdm fun i => p1ncZ (p1ncLN s i)}
    (f : (p1NDomM _ hz).Iso (p1NDom0 s)) (hf : ∀ y : S2 ⊕ S2, f.φ y = y) (ζ : Form E2 twoSpheres)
    (y : S2 ⊕ S2) : f.pullbackForm (ζ : Form E2 (p1NDom0 s)) y = ζ y := by
  have key : ∀ (φ : S22 → S22), φ = id →
      (ζ (φ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ y : E2 →L[ℝ] E2) = ζ y := by
    rintro φ rfl
    rw [mfderiv_id]; exact ContinuousLinearMap.comp_id _
  exact key _ (funext hf)

/-- The pull-back along the isomorphism with the normal form over `a ≠ 0`. -/
lemma p1ka3_pull {s : Fin 3} {a : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2}
    {hQ : Injective fun i => p1ncQ a (p1ncLN s i)}
    (f : (p1nmSph _ hQ).Iso (p1NDomSa s a ha0 ha)) (hf : ∀ y : S2, f.φ y = nodeSa_mob (nodeSa_c a) y)
    (ζ : Form E2 sphere3) (z : S2) :
    f.pullbackForm (ζ : Form E2 (p1NDomSa s a ha0 ha)) z = zwPull (t4kM a) ζ z := by
  have e : (f.φ : S2 → S2) = (t4kM a : S2 → S2) := funext fun y : S2 =>
    (hf y).trans (t4kM_eq ⟨ha0, ha⟩ y).symm
  have key : ∀ (φ ψ : S2 → S2), φ = ψ →
      (ζ (φ z)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) φ z : E2 →L[ℝ] E2) =
        (ζ (ψ z)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) ψ z : E2 →L[ℝ] E2) := by
    rintro φ _ rfl; rfl
  exact key _ _ e

omit F in
lemma p1ka3_u0 (x : OO) {hz : P1NMarkAdm fun i => p1ncZ (p1ncLN D.lab i)}
    (f : (p1NDomM _ hz).Iso (p1hfObj0 hO x).dom) (hf : ∀ y : S2 ⊕ S2, f.φ y = y) (y : S2 ⊕ S2) :
    (p1hfObj0 hO x).u (f.φ y) = p1Mob (D.A.c y) (p1bxPre (ηη x.1.2) y) :=
  congrArg (p1hfObj0 hO x).u (hf y)

omit F in
lemma p1ka3_uSa (x : OO) (ha0 : x.1.1 ≠ 0) {hQ : Injective fun i => p1ncQ x.1.1 (p1ncLN D.lab i)}
    (f : (p1nmSph _ hQ).Iso (p1hfObjSa hO x ha0).dom)
    (hf : ∀ y : S2, f.φ y = nodeSa_mob (nodeSa_c x.1.1) y) (y : S2) :
    (p1hfObjSa hO x ha0).u (f.φ y) =
      p1Mob (p1hfC D.A x.1.1 y) (p1NGl stdCutoff x.1.1 (p1bxPre (ηη x.1.2)) y) := by
  refine (congrArg (p1hfObjSa hO x ha0).u (hf y)).trans ?_
  change p1hfGl D.A stdCutoff x.1.1 (p1bxPre (ηη x.1.2))
    (nodeSa_mobInv (nodeSa_c x.1.1) (nodeSa_mob (nodeSa_c x.1.1) y)) = _
  rw [nodeSa_mobInv_mob (nodeSa_c_ne_one ha0 (p1hf_a_half x))
    (nodeSa_c_ne_I ha0 (p1hf_a_half x))]
  rfl

omit F in
lemma p1ka3_toSa {L : Type 1} [Zero L] {g₀ : L} {J : L → L} (x : OO) (ha0 : x.1.1 ≠ 0)
    (P : P1htReal L g₀ J sphere3 (p1hfMapSa D.A stdCutoff x.1.1 (ηη x.1.2))) (v : L)
    (ζ : Form E2 (p1hfObjSa hO x ha0).dom) :
    (p1htToSa hO x ha0 P).Rep v ζ ↔ P.Rep v (ζ : Form E2 sphere3) := Iff.rfl

/-- The realisation over `a ≠ 0` on the domain of the object and on the sphere. -/
lemma p1ka3_sa_iff (x : OO) (ha0 : x.1.1 ≠ 0) (v : P1htL F x)
    (ζ : Form E2 (p1hfObjSa hO x ha0).dom) : (p1htAtObjSa F hO x ha0).Rep v ζ ↔
      (p1htAtSph F hO x ha0 (p1ht_thin hO x ha0).1 (p1ht_thin hO x ha0).2).Rep v
        (ζ : Form E2 sphere3) :=
  (p1ka3_toSa hO x ha0 (p1htAtMap F hO x ha0) v ζ).trans
    (p1ka3_mapEq (X := sphere3) (p1htAtSph F hO x ha0 (p1ht_thin hO x ha0).1
      (p1ht_thin hO x ha0).2) (p1ht_mapSa x ha0) v ζ)

/-- **The form represented by a vector of the fibre**: it is anti-linear along the map of the
object, and in the normal form it is `dM ∘ (Γ F)` with `F` represented by the vector. -/
theorem p1ka3_out (x : OO) (v : P1htL F x) (ζ : Form E2 (p1hfObj hO x).dom)
    (h : (p1htAt F hO x).Rep v ζ) :
    (∀ y, ζ y ∈ (p1hfObj hO x).dom.antiLinearForms jStd ((p1hfObj hO x).u y) y) ∧
      P1kaOut F.C D.A (p1ncLN D.lab) x.1.1 (ηη x.1.2) (p1htRd F x v) (p1hfObj hO x) ζ := by
  by_cases ha0 : x.1.1 = 0
  · rw [p1htAt, dif_pos ha0] at h
    refine p1ka3_objEq_out (p1htAtObj0 F hO x ha0) (p1hfObj_of_zero hO x ha0).symm
      (Q := fun β v ζ => (∀ y, ζ y ∈ β.dom.antiLinearForms jStd (β.u y) y) ∧
        P1kaOut F.C D.A (p1ncLN D.lab) x.1.1 (ηη x.1.2) (p1htRd F x v) β ζ) ?_ v ζ h
    intro v ζ h
    have h1 := (p1ka3_mapEq (p1htAtTree F hO x ha0) (p1ht_map0 F x) v ζ).1 h
    obtain ⟨k1, k2⟩ := h1
    have hun := (p1ht_hyp F x).unit
    rw [p1ht_kEta F] at k1 k2 hun
    obtain ⟨m1, G, m2, m3, m4⟩ := p1ka3_zero_out F.hL D.A (ηη x.1.2) hun k1 k2
    refine ⟨m1, ⟨fun _ => ?_, fun h' => absurd ha0 h'⟩⟩
    obtain ⟨hz, f, hf⟩ := p1ka3_iso0 D.lab
    refine ⟨hz, G, m2, m3, f, p1ka3_u0 hO x f hf, fun y => ?_⟩
    · exact (p1ka3_pull0 f hf ζ y).trans (m4 y)
  · rw [p1htAt, dif_neg ha0] at h
    refine p1ka3_objEq_out (p1htAtObjSa F hO x ha0) (p1hfObj_of_ne hO x ha0).symm
      (Q := fun β v ζ => (∀ y, ζ y ∈ β.dom.antiLinearForms jStd (β.u y) y) ∧
        P1kaOut F.C D.A (p1ncLN D.lab) x.1.1 (ηη x.1.2) (p1htRd F x v) β ζ) ?_ v ζ h
    intro v ζ h
    have h1 := (p1ka3_sa_iff F hO x ha0 v ζ).1 h
    obtain ⟨m1, G, m2, m3, m4⟩ := p1ka3_ne_out (p1ht_a_mem x ha0) D.A (ηη x.1.2) h1.1 h1.2
    refine ⟨fun y => ?_, ⟨fun h' => absurd h' ha0, fun _ => ?_⟩⟩
    · have := m1 y
      rw [congrFun (p1ht_mapSa x ha0) y] at this
      exact this
    obtain ⟨hQ, f, hf⟩ := p1hk4_domSa D.lab ha0 (p1hf_a_half x)
    refine ⟨hQ, G, m2, m3, f, p1ka3_uSa hO x ha0 f hf, fun y => ?_⟩
    · exact (p1ka3_pull f hf ζ y).trans (m4 y)

/-- **The converse**: the vector `ρ_a w` represents the form which is `dM ∘ (Γ F)` in the normal
form, with `F` represented by `w`. -/
theorem p1ka3_in (x : OO) (w : (ntFib F.C) 0) (v : P1htL F x) (ζ : Form E2 (p1hfObj hO x).dom)
    (hv : p1htRd F x v = p1b3Rho F.C (fun _ => x.1.1) 0 w)
    (h : (∀ y, ζ y ∈ (p1hfObj hO x).dom.antiLinearForms jStd ((p1hfObj hO x).u y) y) ∧
      P1kaInt F.C D.A (p1ncLN D.lab) x.1.1 (ηη x.1.2) w (p1hfObj hO x) ζ) :
    (p1htAt F hO x).Rep v ζ := by
  by_cases ha0 : x.1.1 = 0
  · rw [p1htAt, dif_pos ha0]
    refine p1ka3_objEq_in (p1htAtObj0 F hO x ha0) (p1hfObj_of_zero hO x ha0).symm
      (Q := fun β v ζ => (p1htRd F x v = p1b3Rho F.C (fun _ => x.1.1) 0 w) ∧
        (∀ y, ζ y ∈ β.dom.antiLinearForms jStd (β.u y) y) ∧
        P1kaInt F.C D.A (p1ncLN D.lab) x.1.1 (ηη x.1.2) w β ζ) ?_ v ζ ⟨hv, h⟩
    rintro v ζ ⟨hv, h1, h2⟩
    refine (p1ka3_mapEq (p1htAtTree F hO x ha0) (p1ht_map0 F x) v ζ).2 ?_
    have hun := (p1ht_hyp F x).unit
    rw [p1ht_kEta F] at hun
    obtain ⟨hz, f, hf⟩ := p1ka3_iso0 D.lab
    obtain ⟨hz', G, m3, m4⟩ := h2.zero ha0
    have m5 := m4 f (p1ka3_u0 hO x f hf)
    have e : p1htRd F x v = w := by
      rw [hv, ha0]; exact p1b3Rho_zero F.C w
    have m6 := p1ka3_zero_in (w := w) F.hL D.A (ηη x.1.2) hun (ζ := ζ) h1 m3 fun y =>
      (p1ka3_pull0 f hf ζ y).symm.trans (m5 y)
    rw [← e, ← p1ht_kEta F] at m6
    exact m6
  · rw [p1htAt, dif_neg ha0]
    refine p1ka3_objEq_in (p1htAtObjSa F hO x ha0) (p1hfObj_of_ne hO x ha0).symm
      (Q := fun β v ζ => (p1htRd F x v = p1b3Rho F.C (fun _ => x.1.1) 0 w) ∧
        (∀ y, ζ y ∈ β.dom.antiLinearForms jStd (β.u y) y) ∧
        P1kaInt F.C D.A (p1ncLN D.lab) x.1.1 (ηη x.1.2) w β ζ) ?_ v ζ ⟨hv, h⟩
    rintro v ζ ⟨hv, h1, h2⟩
    refine (p1ka3_sa_iff F hO x ha0 v ζ).2 ?_
    obtain ⟨hQ, f, hf⟩ := p1hk4_domSa D.lab ha0 (p1hf_a_half x)
    obtain ⟨hQ', G, m3, m4⟩ := h2.ne ha0
    have m5 := m4 f (p1ka3_uSa hO x ha0 f hf)
    have hm1 : ∀ y : S2, ζ y ∈ sphere3.antiLinearForms jStd
        (p1Mob (p1htCc D.A x.1.1 y) (p1bz12U x.1.1 (ηη x.1.2) p1bxId y)) y := fun y => by
      have h3 : ζ y ∈ sphere3.antiLinearForms jStd
        (p1hfMapSa D.A stdCutoff x.1.1 (ηη x.1.2) y) y := h1 y
      rw [← congrFun (p1ht_mapSa x ha0) y] at h3
      exact h3
    have m6 := p1ka3_ne_in (p1ht_a_mem x ha0) D.A (ηη x.1.2) F.hs0 (p1ht_a_lt F x) (w := w)
      (ζ := ζ) hm1 m3
      fun z => (p1ka3_pull f hf ζ z).symm.trans (m5 z)
    rw [← hv] at m6
    exact m6

end Chart

end GWMemoir
