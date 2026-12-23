import GWMemoir.P1Kw20
import GWMemoir.P1Ks13

/-!
# The memoir's bundle charts of `W` for a compatible `J`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and formula
(3.9), for the target `(S², J)`, with `ψ : (S², jStd) → (S², J)` biholomorphic.  The object `α` goes
to `ψ ∘ α` and the form `ζ` to `dψ ∘ ζ`.

* `P1kwModJ`, `P1kwRpJ`: the forms of the memoir's bundle charts of the types `S` and `N`, in terms
  of `J`; **`p1kwModJ_iff`**, **`p1kwRpJ_iff`**: they are the images of the forms of the charts for
  `jStd` built from the pulled back data;
* `P1zbB.push`: a bundle chart of `W` as a chart of the bundle for `J`;
* **`p1kwZ_bundles_J`**: the total family for `J`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.CylinderSobolev
  GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)

variable {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) (hJ : P1jcTame J)

/-! ## 1. Forms along `ψ ∘ u` -/

lemma p1kw_and_congr {a b c d : Prop} (h : a ↔ b) (h' : a → (c ↔ d)) : a ∧ c ↔ b ∧ d :=
  ⟨fun k => ⟨h.1 k.1, (h' k.1).1 k.2⟩, fun k => ⟨h.2 k.1, (h' (h.2 k.1)).2 k.2⟩⟩

/-- The form `dψ ∘ ξ` along `ψ ∘ u`. -/
def P1jcUnif.Df {n : ℕ} {Y : NodalSurface n} (u : Y.S → S2) (ξ : Form E2 Y) : Form E2 Y :=
  fun y => (p1jcD U.ψ (u y)).comp (ξ y)

lemma P1jcUnif.D_symm_r (q : S2) (v : E2) : p1jcD U.ψ q (p1jcD U.ψ.symm (U.ψ q) v) = v := by
  have h := U.D_symm' (U.ψ q) v
  rwa [U.ψ.symm_apply_apply] at h

lemma P1jcUnif.Df_surj {n : ℕ} {Y : NodalSurface n} (u : Y.S → S2) (ζ : Form E2 Y) :
    ∃ ξ, U.Df u ξ = ζ :=
  ⟨fun y => (p1jcD U.ψ.symm (U.ψ (u y))).comp (ζ y),
    funext fun y => ContinuousLinearMap.ext fun v => U.D_symm_r (u y) (ζ y v)⟩

lemma P1jcUnif.D_eq (q : S2) (A B : E2 →L[ℝ] E2) :
    (p1jcD U.ψ q).comp A = (p1jcD U.ψ q).comp B ↔ A = B :=
  ⟨fun h => ContinuousLinearMap.ext fun v => U.D_inj q (congrArg (fun T : E2 →L[ℝ] E2 => T v) h),
    fun h => h ▸ rfl⟩

lemma P1jcUnif.Df_anti {n : ℕ} {Y : NodalSurface n} (u : Y.S → S2) (ξ : Form E2 Y) (y : Y.S) :
    U.Df u ξ y ∈ Y.antiLinearForms J (U.ψ (u y)) y ↔ ξ y ∈ Y.antiLinearForms jStd (u y) y := by
  refine (NodalSurface.mem_antiLinearForms J Y).trans (Iff.trans
    (forall_congr' fun v => ?_) (NodalSurface.mem_antiLinearForms jStd Y).symm)
  change J.J (U.ψ (u y)) (p1jcD U.ψ (u y) (ξ y v)) = -(p1jcD U.ψ (u y) (ξ y (Y.j.J y v))) ↔
    jStdMap (u y) (ξ y v) = -(ξ y (Y.j.J y v))
  rw [← U.holo, ← map_neg]
  exact (U.D_inj _).eq_iff

/-! ## 2. Type `S` -/

/-- **The forms of the memoir's bundle chart for `J` at a smooth map**: up to the identification of
the domain with `S²` the map is `L(ψ u, dψ η)` and the form is `Γ(ψ u, dψ η) ∘ (dψ ∘ ξ)`. -/
def P1kwModJ {L : LocalAddition E2 S2} (T : P1kwTrJ J L) (C : P1ggCentre) {d : ℝ} (z : C.W 0)
    (w : (p1olbFb C) 0) (β : StableMap omS2 3 3 d) (ζ : Form E2 β.dom) : Prop :=
  ∃ (φ : β.dom.Iso sphere3) (ξ : Form E2 sphere3),
    (∀ y : S2, L.ex ⟨U.ψ (C.u y), p1jcD U.ψ (C.u y) (p1g20Sec C z y)⟩ = β.u (φ.symm.φ y)) ∧
    IsAntiOff jStd sphere3 C.u ξ ∧
    IsFormRep (A := C.A) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ w.1 ∧
    ∀ y : S2, (φ.symm.pullbackForm ζ : Form E2 sphere3) y =
      (T.Γ (U.ψ (C.u y)) (p1jcD U.ψ (C.u y) (p1g20Sec C z y))).comp (U.Df (Y := sphere3) C.u ξ y)

/-- **The forms of the memoir's bundle chart for `J` are the forms `dψ ∘ ζ`** for the forms `ζ` of
the bundle chart for `jStd` with the pulled back data. -/
theorem p1kwModJ_iff {L : LocalAddition E2 S2} (T : P1kwTrJ J L) (C : P1ggCentre) (z : C.W 0)
    (w : (p1olbFb C) 0) (α : StableMap omS2 3 3 p1zfd) (ζ : Form E2 α.dom) :
    P1kwModJ U T C z w (p1hqPush U hJ α) (p1ksPost U hJ α ζ) ↔ P1kwMod (T.pull U) C z w α ζ := by
  refine exists_congr fun φ => exists_congr fun ξ => ?_
  have h1 : ∀ y : S2, (L.ex ⟨U.ψ (C.u y), p1jcD U.ψ (C.u y) (p1g20Sec C z y)⟩ =
      (p1hqPush U hJ α).u (φ.symm.φ y)) ↔
      (U.pullL L).ex ⟨C.u y, p1g20Sec C z y⟩ = α.u (φ.symm.φ y) := fun y => by
    rw [← U.pullL_ex L]; exact U.ψ.injective.eq_iff
  refine p1kw_and_congr (forall_congr' h1) fun hm => and_congr_right fun _ => and_congr_right
    fun _ => (forall_congr' fun y => ?_).trans funext_iff.symm
  have e : U.ψ.symm (L.ex ⟨U.ψ (C.u y), p1jcD U.ψ (C.u y) (p1g20Sec C z y)⟩) = α.u (φ.symm.φ y) :=
    (h1 y).1 (hm y)
  refine Iff.trans (Eq.congr_right ?_) (U.D_eq (α.u (φ.symm.φ y)) (φ.symm.pullbackForm ζ y) _)
  refine ContinuousLinearMap.ext fun v => ?_
  have k := U.D_cj (C.u y) (L.ex ⟨U.ψ (C.u y), p1jcD U.ψ (C.u y) (p1g20Sec C z y)⟩)
    (T.Γ (U.ψ (C.u y)) (p1jcD U.ψ (C.u y) (p1g20Sec C z y))) (ξ y v)
  rw [e] at k
  exact k.symm

/-! ## 3. Type `N` -/

/-- The chart `χ ∘ ψ` of `S²`. -/
def P1jcUnif.pc (χ : OpenPartialHomeomorph S2 E2) : OpenPartialHomeomorph S2 E2 :=
  U.ψ.toHomeomorph.toOpenPartialHomeomorph.trans χ

/-- `ψ ∘ ⊕_a W = ⊕_a (ψ ∘ W)`, in the charts `χ ∘ ψ` and `χ`. -/
lemma P1jcUnif.pc_gl (χ : OpenPartialHomeomorph S2 E2) (β : ℝ → ℝ) (a : ℂ) (W : twoSpheres.S → S2)
    (y : S2) : U.ψ (p1kjGl (U.pc χ) β a W y) = p1kjGl χ β a (fun z => U.ψ (W z)) y := by
  unfold p1kjGl
  rw [apply_ite U.ψ, apply_ite U.ψ]
  congr 2
  exact U.ψ.apply_symm_apply _

lemma P1jcUnif.pc_dp (χ : OpenPartialHomeomorph S2 E2) (q : S2) (v : E2) :
    p1kwDp (U.pc χ) q v = p1kwDp χ (U.ψ q) (p1jcD U.ψ q v) := by
  have hD := (U.smooth q).mdifferentiableAt (by simp)
  by_cases h : MDifferentiableAt 𝐈 𝐈 χ (U.ψ q)
  · exact congrArg (fun T : E2 →L[ℝ] E2 => T v) (mfderiv_comp q h hD)
  · have h' : ¬ MDifferentiableAt 𝐈 𝐈 (U.pc χ) q := fun k => h (by
      have k' : MDifferentiableAt 𝐈 𝐈 (U.pc χ) (U.ψ.symm (U.ψ q)) := by
        rwa [U.ψ.symm_apply_apply]
      have e : (χ : S2 → E2) = U.pc χ ∘ U.ψ.symm := funext fun x =>
        congrArg χ (U.ψ.apply_symm_apply x).symm
      rw [e]
      exact k'.comp _ ((U.smooth_symm _).mdifferentiableAt (by simp)))
    unfold p1kwDp
    rw [mfderiv_zero_of_not_mdifferentiableAt h, mfderiv_zero_of_not_mdifferentiableAt h']
    rfl

/-- **The memoir's hat glueing for `J`**: as `GWMemoir.P1kwHat`, with forms anti-linear for `J`. -/
structure P1kwHatJ (J : AlmostComplexStructure E2 S2) (χ : OpenPartialHomeomorph S2 E2) (a : ℂ)
    (u : twoSpheres.S → S2) (ξ : Form E2 twoSpheres) (Ξ : Form E2 sphere3) : Prop where
  anti : ∀ y : S2, Ξ y ∈ sphere3.antiLinearForms J (p1kjGl χ stdCutoff a u y) y
  one : ∀ y : S2, zyB a y = 1 → Ξ y = ξ (Sum.inl y)
  zero : ∀ y : S2, zyB a y = 0 → Ξ y = zwPull (t4kI a) (zwSide Sum.inr ξ) y
  mid : ∀ p : ℝ × ℝ, zyB a (zyPS p) ≠ 0 → zyB a (zyPS p) ≠ 1 →
    p1kwDp χ (p1kjGl χ stdCutoff a u (zyPS p)) (Ξ (zyPS p) (zyDS p)) =
      zyB a (zyPS p) • p1kwDp χ (u (Sum.inl (zyPS p))) (ξ (Sum.inl (zyPS p)) (zyDS p)) +
      (1 - zyB a (zyPS p)) • p1kwDp χ (u (Sum.inr (t4kI a (zyPS p))))
        (zwPull (t4kI a) (zwSide Sum.inr ξ) (zyPS p) (zyDS p))

/-- **`dψ ∘ (⊕̂_a ξ) = ⊕̂_a (dψ ∘ ξ)`.** -/
lemma P1jcUnif.hat_iff (χ : OpenPartialHomeomorph S2 E2) {a : ℂ} (ha : a ∈ t4kΛ)
    (u : twoSpheres.S → S2) (ξ : Form E2 twoSpheres) (Ξ : Form E2 sphere3) :
    P1kwHatJ J χ a (fun z => U.ψ (u z)) (U.Df u ξ)
      (U.Df (Y := sphere3) (p1kjGl (U.pc χ) stdCutoff a u) Ξ) ↔ P1kwHat (U.pc χ) a u ξ Ξ := by
  have h1 : (∀ y : S2, U.Df (Y := sphere3) (p1kjGl (U.pc χ) stdCutoff a u) Ξ y ∈
      sphere3.antiLinearForms J (p1kjGl χ stdCutoff a (fun z => U.ψ (u z)) y) y) ↔
      ∀ y : S2, Ξ y ∈ sphere3.antiLinearForms jStd (p1kjGl (U.pc χ) stdCutoff a u y) y :=
    forall_congr' fun y => by
      rw [← U.pc_gl]; exact U.Df_anti (Y := sphere3) (p1kjGl (U.pc χ) stdCutoff a u) Ξ y
  have h2 : (∀ y : S2, zyB a y = 1 → U.Df (Y := sphere3) (p1kjGl (U.pc χ) stdCutoff a u) Ξ y =
      U.Df u ξ (Sum.inl y)) ↔ ∀ y : S2, zyB a y = 1 → Ξ y = ξ (Sum.inl y) :=
    forall_congr' fun y => forall_congr' fun h => by
      change (p1jcD U.ψ (p1kjGl (U.pc χ) stdCutoff a u y)).comp (Ξ y) =
        (p1jcD U.ψ (u (Sum.inl y))).comp (ξ (Sum.inl y)) ↔ _
      rw [p1kwGl_one h]; exact U.D_eq _ _ _
  have h3 : (∀ y : S2, zyB a y = 0 → U.Df (Y := sphere3) (p1kjGl (U.pc χ) stdCutoff a u) Ξ y =
      zwPull (t4kI a) (zwSide Sum.inr (U.Df u ξ)) y) ↔
      ∀ y : S2, zyB a y = 0 → Ξ y = zwPull (t4kI a) (zwSide Sum.inr ξ) y :=
    forall_congr' fun y => forall_congr' fun h => by
      change (p1jcD U.ψ (p1kjGl (U.pc χ) stdCutoff a u y)).comp (Ξ y) =
        (p1jcD U.ψ (u (Sum.inr (t4kI a y)))).comp (zwPull (t4kI a) (zwSide Sum.inr ξ) y) ↔ _
      rw [p1kwGl_zero ha h]; exact U.D_eq _ _ _
  have h4 : ∀ p : ℝ × ℝ,
      (p1kwDp χ (p1kjGl χ stdCutoff a (fun z => U.ψ (u z)) (zyPS p))
        (U.Df (Y := sphere3) (p1kjGl (U.pc χ) stdCutoff a u) Ξ (zyPS p) (zyDS p)) =
      zyB a (zyPS p) • p1kwDp χ (U.ψ (u (Sum.inl (zyPS p))))
          (U.Df u ξ (Sum.inl (zyPS p)) (zyDS p)) +
        (1 - zyB a (zyPS p)) • p1kwDp χ (U.ψ (u (Sum.inr (t4kI a (zyPS p)))))
          (zwPull (t4kI a) (zwSide Sum.inr (U.Df u ξ)) (zyPS p) (zyDS p))) ↔
      p1kwDp (U.pc χ) (p1kjGl (U.pc χ) stdCutoff a u (zyPS p)) (Ξ (zyPS p) (zyDS p)) =
        zyB a (zyPS p) • p1kwDp (U.pc χ) (u (Sum.inl (zyPS p))) (ξ (Sum.inl (zyPS p)) (zyDS p)) +
        (1 - zyB a (zyPS p)) • p1kwDp (U.pc χ) (u (Sum.inr (t4kI a (zyPS p))))
          (zwPull (t4kI a) (zwSide Sum.inr ξ) (zyPS p) (zyDS p)) := fun p => by
    rw [← U.pc_gl, U.pc_dp, U.pc_dp, U.pc_dp]
    exact Iff.rfl
  exact ⟨fun h => ⟨h1.1 h.anti, h2.1 h.one, h3.1 h.zero, fun p k k' => (h4 p).1 (h.mid p k k')⟩,
    fun h => ⟨h1.2 h.anti, h2.2 h.one, h3.2 h.zero, fun p k k' => (h4 p).2 (h.mid p k k')⟩⟩

/-- A form on an object read on the normal form `Y`, for `J`: `f^*ζ = Γ(u, v) ∘ Ξ`. -/
def P1kwOutJ (Y : NodalSurface 3) (X : P1kwGJ J) (u v : Y.S → S2) {d : ℝ} (β : StableMap omS2 3 3 d)
    (Ξ : Form E2 Y) (ζ : Form E2 β.dom) : Prop :=
  ∃ f : Y.Iso β.dom, (∀ y, β.u (f.φ y) = v y) ∧
    ∀ y, f.pullbackForm ζ y = (X.G (u y) (v y)).comp (Ξ y)

lemma p1kwOutJ_iff (Y : NodalSurface 3) (X : P1kwGJ J) (u v : Y.S → S2)
    (α : StableMap omS2 3 3 p1zfd) (Ξ : Form E2 Y) (ζ : Form E2 α.dom) :
    P1kwOutJ Y X (fun y => U.ψ (u y)) (fun y => U.ψ (v y)) (p1hqPush U hJ α) (U.Df u Ξ)
      (p1ksPost U hJ α ζ) ↔ P1kwOut Y (X.pull U) u v α Ξ ζ := by
  refine exists_congr fun f => p1kw_and_congr (forall_congr' fun y => U.ψ.injective.eq_iff)
    fun hm => forall_congr' fun y => ?_
  have e : α.u (f.φ y) = v y := U.ψ.injective (hm y)
  refine Iff.trans (Eq.congr_right ?_) (U.D_eq (α.u (f.φ y)) (f.pullbackForm ζ y) _)
  refine ContinuousLinearMap.ext fun w => ?_
  have k : ∀ q, q = v y → p1jcD U.ψ q ((X.pull U).G (u y) (v y) (Ξ y w)) =
      X.G (U.ψ (u y)) (U.ψ (v y)) (p1jcD U.ψ (u y) (Ξ y w)) := by
    rintro _ rfl; exact X.D_pull U (u y) (v y) (Ξ y w)
  exact (k _ e).symm

section Obj

variable (C : NTChart sphTree2 ntCentre2)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (X : P1kwGJ J) (T : P1hdTw twoSpheres)
  (χ : OpenPartialHomeomorph S2 E2) (y₀ : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0) (S : ℝ)
  (l : Fin 3 → Fin 3)

/-- **The forms of the memoir's bundle chart for `J` at a smooth map with one node**: the vector
`w` over `a` represents the form `Γ(⊕_a u, ⊕_a V) ⊕̂_a ξ` on the stable map `⊕_a V`, where
`u = ψ ∘ u₀`, the form `ξ = dψ ∘ ξ₀` along `u` has the fibre coordinate `w`, and the glueings are
those of the chart `χ` at the nodal value. -/
structure P1kwRpJ (a : ℂ) (V : twoSpheres.S → S2) (w : (ntFib C) 0) {d : ℝ}
    (β : StableMap omS2 3 3 d) (ζ : Form E2 β.dom) : Prop where
  anti : ∀ y, ζ y ∈ β.dom.antiLinearForms J (β.u y) y
  zero : a = 0 → ∃ (hz : P1NMarkAdm fun i => p1ncZ (l i)) (F ξ : Form E2 twoSpheres), P1kwFull F ∧
    IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (F : Form E2 sphTree2.X) w.1 ∧ P1kwXi C hA hD T (U.pc χ) y₀ S F ξ ∧
      P1kwOutJ (p1NDomM _ hz) X (fun z => U.ψ (p1kwU C hA hD T y₀ z)) V β
        (U.Df (p1kwU C hA hD T y₀) ξ) ζ
  ne : a ≠ 0 → ∃ (hQ : Injective fun i => p1ncQ a (l i)) (F ξ : Form E2 twoSpheres)
    (Ξ : Form E2 sphere3), P1kwFull F ∧
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
        (F : Form E2 sphTree2.X) w.1 ∧ P1kwXi C hA hD T (U.pc χ) y₀ S F ξ ∧
      P1kwHatJ J χ a (fun z => U.ψ (p1kwU C hA hD T y₀ z)) (U.Df (p1kwU C hA hD T y₀) ξ) Ξ ∧
        P1kwOutJ (p1nmSph _ hQ) X (p1kjGl χ stdCutoff a fun z => U.ψ (p1kwU C hA hD T y₀ z))
          (p1kjGl χ stdCutoff a V) β Ξ ζ

/-- **The forms of the memoir's bundle chart for `J` are the forms `dψ ∘ ζ`** for the forms `ζ` of
the bundle chart for `jStd` with the pulled back data. -/
theorem p1kwRpJ_iff {a : ℂ} (ha : ‖a‖ < 1 / 2) (V : twoSpheres.S → S2) (w : (ntFib C) 0)
    (α : StableMap omS2 3 3 p1zfd) (ζ : Form E2 α.dom) :
    P1kwRpJ U C hA hD X T χ y₀ S l a (fun z => U.ψ (V z)) w (p1hqPush U hJ α)
      (p1ksPost U hJ α ζ) ↔
      P1kwRp C hA hD (X.pull U) T (U.pc χ) y₀ S l a V w α ζ := by
  have eG : ∀ W : twoSpheres.S → S2, p1kjGl χ stdCutoff a (fun z => U.ψ (W z)) =
      fun y => U.ψ (p1kjGl (U.pc χ) stdCutoff a W y) := fun W =>
    funext fun y => (U.pc_gl χ _ a W y).symm
  constructor
  · intro h
    refine ⟨fun y => (p1ksPost_anti U hJ α ζ y).1 (h.anti y), fun h0 => ?_, fun h0 => ?_⟩
    · obtain ⟨hz, F, ξ, h1, h2, h3, h4⟩ := h.zero h0
      exact ⟨hz, F, ξ, h1, h2, h3, (p1kwOutJ_iff U hJ (p1NDomM _ hz) X _ V α ξ ζ).1 h4⟩
    · obtain ⟨hQ, F, ξ, Ξ', h1, h2, h3, h4, h5⟩ := h.ne h0
      obtain ⟨Ξ, rfl⟩ := U.Df_surj (Y := sphere3)
        (p1kjGl (U.pc χ) stdCutoff a (p1kwU C hA hD T y₀)) Ξ'
      rw [eG, eG] at h5
      exact ⟨hQ, F, ξ, Ξ, h1, h2, h3, (U.hat_iff χ ⟨h0, ha⟩ _ ξ Ξ).1 h4,
        (p1kwOutJ_iff U hJ (p1nmSph _ hQ) X _ _ α Ξ ζ).1 h5⟩
  · intro h
    refine ⟨fun y => (p1ksPost_anti U hJ α ζ y).2 (h.anti y), fun h0 => ?_, fun h0 => ?_⟩
    · obtain ⟨hz, F, ξ, h1, h2, h3, h4⟩ := h.zero h0
      exact ⟨hz, F, ξ, h1, h2, h3, (p1kwOutJ_iff U hJ (p1NDomM _ hz) X _ V α ξ ζ).2 h4⟩
    · obtain ⟨hQ, F, ξ, Ξ, h1, h2, h3, h4, h5⟩ := h.ne h0
      refine ⟨hQ, F, ξ, _, h1, h2, h3, (U.hat_iff χ ⟨h0, ha⟩ _ ξ Ξ).2 h4, ?_⟩
      rw [eG, eG]
      exact (p1kwOutJ_iff U hJ (p1nmSph _ hQ) X _ _ α Ξ ζ).2 h5

end Obj

end GWMemoir
