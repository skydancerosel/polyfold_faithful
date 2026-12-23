import GWMemoir.P1Kw14
import GWMemoir.P1Hn10

/-!
# The forms of the memoir's bundle on a stable map

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, formula (3.9)
and §4.4.

* `P1kwOut`: a form on an object, read on a normal form, is `Γ(U, V) ∘ Ξ`;
* **`P1kwRp`**: the relation between a vector over `(a, η)` and a form on the stable map
  `⊕_a exp_u(η)`: the vector is the fibre coordinate of a form `ξ` along `u`, and the form on the
  stable map is `Γ(⊕_a u, ⊕_a exp_u(η)) ⊕̂_a ξ`;
* `P1kwRd`: the reading of a form on the two sides of the neck; **`P1kwRp.mem`**, **`p1kw_rp_of`**:
  the relation in terms of `GWMemoir.P1kwMem`;
* `p1kw_own_out`, `p1kw_own_in`: the same for the bundle over `W`;
* **`p1kw_rp_exists_zero`**, **`p1kw_rp_exists_ne`**: every vector represents a form.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- **A form on an object, read on the normal form `Y`**: `f^*ζ = Γ(U, V) ∘ Ξ` for some isomorphism
`f` with `u ∘ f = V`. -/
def P1kwOut (Y : NodalSurface 3) (X : P1kwG) (U V : Y.S → S2) {d : ℝ} (α : StableMap omS2 3 3 d)
    (Ξ : Form E2 Y) (ζ : Form E2 α.dom) : Prop :=
  ∃ f : Y.Iso α.dom, (∀ y, α.u (f.φ y) = V y) ∧
    ∀ y, f.pullbackForm ζ y = (X.G (U y) (V y)).comp (Ξ y)

section Obj

variable (C : NTChart sphTree2 ntCentre2)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (X : P1kwG) (T : P1hdTw twoSpheres)
  (ψ : OpenPartialHomeomorph S2 E2) (y₀ : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0) (S : ℝ)
  (l : Fin 3 → Fin 3)

local notation "ηA" => p1NEta hA C.δ C.h0 C.hmono hD
local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- **The forms of the memoir's bundle**: the vector `w` over `a` represents the form
`Γ(⊕_a u, ⊕_a V) ⊕̂_a ξ` on the stable map `⊕_a V`, where `ξ` is the form along the centre `u` with
the fibre coordinate `w`. -/
structure P1kwRp (a : ℂ) (V : twoSpheres.S → S2) (w : (ntFib C) 0) {d : ℝ}
    (α : StableMap omS2 3 3 d) (ζ : Form E2 α.dom) : Prop where
  anti : ∀ y, ζ y ∈ α.dom.antiLinearForms jStd (α.u y) y
  zero : a = 0 → ∃ (hz : P1NMarkAdm fun i => p1ncZ (l i)) (F ξ : Form E2 twoSpheres), P1kwFull F ∧
    repC (F : Form E2 sphTree2.X) w.1 ∧ P1kwXi C hA hD T ψ y₀ S F ξ ∧
      P1kwOut (p1NDomM _ hz) X (p1kwU C hA hD T y₀) V α ξ ζ
  ne : a ≠ 0 → ∃ (hQ : Injective fun i => p1ncQ a (l i)) (F ξ : Form E2 twoSpheres)
    (Ξ : Form E2 sphere3), P1kwFull F ∧ repC (F : Form E2 sphTree2.X) w.1 ∧
      P1kwXi C hA hD T ψ y₀ S F ξ ∧ P1kwHat ψ a (p1kwU C hA hD T y₀) ξ Ξ ∧
        P1kwOut (p1nmSph _ hQ) X (p1kjGl ψ stdCutoff a (p1kwU C hA hD T y₀))
          (p1kjGl ψ stdCutoff a V) α Ξ ζ

/-- **The reading of a form on the two sides of the neck**, `f^*ζ = dM_T Ω`. -/
structure P1kwRd (a : ℂ) (η : Section E2 twoSpheres) {d : ℝ} (α : StableMap omS2 3 3 d)
    (ζ : Form E2 α.dom) (ΩP ΩM : Form E2 sphere3) : Prop where
  zero : a = 0 → ∃ hz : P1NMarkAdm fun i => p1ncZ (l i),
    P1hnOut (p1NDomM _ hz) T.c (p1bxPre η) α (p1byTwo ΩP ΩM) ζ
  ne : a ≠ 0 → ∃ hQ : Injective fun i => p1ncQ a (l i),
    P1hnOut (p1nmSph _ hQ) (p1hfC T a) (p1NGl stdCutoff a (p1bxPre η)) α ΩP ζ
  conj : a ≠ 0 → ΩM = zwPull (t4kI a) ΩP

/-- `V` is the map of `x₂`: `⊕_a V = M_T ⊕_a W_{x₂}`. -/
def P1kwCy (a : ℂ) (V : twoSpheres.S → S2) (x₂ : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0) : Prop :=
  (a = 0 → ∀ z, p1Mob (T.c z) (p1bxPre (p1NEta hA C.δ C.h0 C.hmono hD x₂) z) = V z) ∧
  (a ≠ 0 → ∀ y, p1Mob (p1hfC T a y) (p1NGl stdCutoff a
    (p1bxPre (p1NEta hA C.δ C.h0 C.hmono hD x₂)) y) = p1kjGl ψ stdCutoff a V y)

variable {C hA hD X T ψ y₀ S l} {ε : ℝ} {f f' : E2 × E2 × ℝ → E2 →L[ℝ] E2}
  (H : P1kwSt C hA hD X T ψ y₀ S ε f f') {a : ℂ}
  {x₁ x₂ : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0} (G : P1kwGp C hA hD X T ψ y₀ S ε a x₁ x₂)
  (hx : P1kwCx C hA hD T ψ y₀ a x₁) {V : twoSpheres.S → S2} (hy : P1kwCy C hA hD T ψ a V x₂)
  {d : ℝ} {α : StableMap omS2 3 3 d}

include G hx hy in
/-- **A form of the memoir's bundle in terms of `GWMemoir.P1kwMem`.** -/
theorem P1kwRp.mem {w : (ntFib C) 0} {ζ : Form E2 α.dom}
    (h : P1kwRp C hA hD X T ψ y₀ S l a V w α ζ) : ∃ ΩP ΩM : Form E2 sphere3,
      P1kwRd T l a (ηA x₂) α ζ ΩP ΩM ∧ P1kwMem C hA hD X T ψ y₀ S a x₁ x₂ w ΩP ΩM := by
  by_cases h0 : a = 0
  · obtain ⟨hz, F, ξ, k1, k2, k3, φ, k4, k5⟩ := h.zero h0
    have hc := hx.1 h0
    have hv := hy.1 h0
    refine ⟨fun z => (p1htDi (X := twoSpheres) T.c (p1bxPre (ηA x₂)) (Sum.inl z)).comp
        (φ.pullbackForm ζ (Sum.inl z)),
      fun w => (p1htDi (X := twoSpheres) T.c (p1bxPre (ηA x₂)) (Sum.inr w)).comp
        (φ.pullbackForm ζ (Sum.inr w)),
      ⟨fun _ => ⟨hz, φ, fun y => (k4 y).trans (hv y).symm, fun y => ?_⟩, fun h => absurd h0 h,
        fun h => absurd h0 h⟩,
      F, ξ, k1, k2, k3, _, _, ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h0 h⟩, fun z _ => ?_,
        fun z _ => ?_⟩
    · rcases y with y | y
      · exact (p1ka3_d_Di (X := twoSpheres) (c := T.c) (u := p1bxPre (ηA x₂))
          (y := Sum.inl y) _).symm
      · exact (p1ka3_d_Di (X := twoSpheres) (c := T.c) (u := p1bxPre (ηA x₂))
          (y := Sum.inr y) _).symm
    · rw [p1buc6_mfar (Or.inl h0), p1buc6_mfar (Or.inl h0)]
      refine (p1ka3_d_Di (X := twoSpheres) (c := T.c) (u := p1bxPre (ηA x₂))
        (y := Sum.inl z) _).trans ((k5 (Sum.inl z)).trans ?_)
      exact congrArg₂ (fun p q : S2 => (X.G p q).comp (ξ (Sum.inl z))) (hc (Sum.inl z)).symm (hv (Sum.inl z)).symm
    · rw [p1buc6_mfar' G.half (p1bxPre_inr_source _ z) (Or.inl h0),
        p1buc6_mfar' G.half (p1bxPre_inr_source _ z) (Or.inl h0)]
      refine (p1ka3_d_Di (X := twoSpheres) (c := T.c) (u := p1bxPre (ηA x₂))
        (y := Sum.inr z) _).trans ((k5 (Sum.inr z)).trans ?_)
      exact congrArg₂ (fun p q : S2 => (X.G p q).comp (ξ (Sum.inr z))) (hc (Sum.inr z)).symm (hv (Sum.inr z)).symm
  · obtain ⟨hQ, F, ξ, Ξ, k1, k2, k3, k6, φ, k4, k5⟩ := h.ne h0
    have hc := hx.2 h0
    have hv := hy.2 h0
    have ha : a ∈ t4kΛ := ⟨h0, G.half⟩
    obtain ⟨ΩP, hΩ⟩ : ∃ ΩP : Form E2 sphere3, ∀ y : S2, ΩP y =
        (p1htDi (X := sphere3) (p1hfC T a) (p1NGl stdCutoff a (p1bxPre (ηA x₂))) y).comp
          (φ.pullbackForm ζ y) := ⟨_, fun _ => rfl⟩
    have hd : ∀ y : S2, ((p1MobAut (p1hfC T a y)).d (p1NGl stdCutoff a (p1bxPre (ηA x₂)) y)).comp
        (ΩP y) = φ.pullbackForm ζ y := fun y => by
      rw [hΩ]
      exact p1ka3_d_Di (X := sphere3) (c := p1hfC T a)
        (u := p1NGl stdCutoff a (p1bxPre (ηA x₂))) (y := y) _
    have hd' : ∀ y : S2, ((p1MobAut (p1hfC T a y)).d (p1NGl stdCutoff a (p1bxPre (ηA x₂)) y)).comp
        (ΩP y) = (X.G (p1Mob (p1hfC T a y) (p1NGl stdCutoff a (p1bxPre (ηA x₁)) y))
          (p1Mob (p1hfC T a y) (p1NGl stdCutoff a (p1bxPre (ηA x₂)) y))).comp (Ξ y) := fun y => by
      rw [hd, hv, hc]; exact k5 y
    refine ⟨ΩP, zwPull (t4kI a) ΩP, ⟨fun h => absurd h h0, fun _ => ⟨hQ, φ,
      fun y => (k4 y).trans (hv y).symm, fun y => (hd y).symm⟩, fun _ => rfl⟩,
      F, ξ, k1, k2, k3, Ξ, zwPull (t4kI a) Ξ, ⟨fun h => absurd h h0, fun _ => ⟨k6, rfl⟩⟩,
      fun z hz => ?_, fun w hw => ?_⟩
    · rw [p1buc6_Pm1 h0, p1buc6_Pm1 h0, ← G.tP h0 z hz]
      exact hd' z
    · rw [p1buc6_Mm1 h0, p1buc6_Mm1 h0, ← G.tM h0 w hw]
      exact congrArg (fun L : E2 →L[ℝ] E2 =>
        L.comp (mfderiv 𝐈 𝐈 (t4kI a) w : E2 →L[ℝ] E2)) (hd' (t4kI a w))

include G hx hy in
/-- **The converse.** -/
theorem p1kw_rp_of {w : (ntFib C) 0} {ζ : Form E2 α.dom} {ΩP ΩM : Form E2 sphere3}
    (hanti : ∀ y, ζ y ∈ α.dom.antiLinearForms jStd (α.u y) y)
    (hr : P1kwRd T l a (ηA x₂) α ζ ΩP ΩM) (h : P1kwMem C hA hD X T ψ y₀ S a x₁ x₂ w ΩP ΩM) :
    P1kwRp C hA hD X T ψ y₀ S l a V w α ζ := by
  obtain ⟨F, ξ, k1, k2, k3, ΞP, ΞM, k6, k7⟩ := h
  refine ⟨hanti, fun h0 => ?_, fun h0 => ?_⟩
  · obtain ⟨hz, φ, m1, m2⟩ := hr.zero h0
    have hc := hx.1 h0
    have hv := hy.1 h0
    obtain ⟨rfl, rfl⟩ := k6.zero h0
    refine ⟨hz, F, ξ, k1, k2, k3, φ, fun y => (m1 y).trans (hv y), fun y => (m2 y).trans ?_⟩
    rcases y with y | y
    · have e := k7.P y (Or.inl h0)
      rw [p1buc6_mfar (Or.inl h0), p1buc6_mfar (Or.inl h0)] at e
      refine Eq.trans e ?_
      exact congrArg₂ (fun p q : S2 => (X.G p q).comp (ξ (Sum.inl y))) (hc (Sum.inl y)) (hv (Sum.inl y))
    · have e := k7.M y (Or.inl h0)
      rw [p1buc6_mfar' G.half (p1bxPre_inr_source _ y) (Or.inl h0),
        p1buc6_mfar' G.half (p1bxPre_inr_source _ y) (Or.inl h0)] at e
      refine Eq.trans e ?_
      exact congrArg₂ (fun p q : S2 => (X.G p q).comp (ξ (Sum.inr y))) (hc (Sum.inr y)) (hv (Sum.inr y))
  · obtain ⟨hQ, φ, m1, m2⟩ := hr.ne h0
    have hc := hx.2 h0
    have hv := hy.2 h0
    have ha : a ∈ t4kΛ := ⟨h0, G.half⟩
    obtain ⟨k8, k9⟩ := k6.ne h0
    refine ⟨hQ, F, ξ, ΞP, k1, k2, k3, k8, φ, fun y => (m1 y).trans (hv y),
      fun y => (m2 y).trans ?_⟩
    have e : zwPull (t4kI a) ΞP = ΞM := k9.symm
    have key : ((p1MobAut (p1hfC T a y)).d (p1NGl stdCutoff a (p1bxPre (ηA x₂)) y)).comp
        (ΩP y) = (X.G (p1Mob (p1hfC T a y) (p1NGl stdCutoff a (p1bxPre (ηA x₁)) y))
          (p1Mob (p1hfC T a y) (p1NGl stdCutoff a (p1bxPre (ηA x₂)) y))).comp (ΞP y) := by
      refine congrFun (p1kw_ext_of_sides ha (Ξ := fun y : S2 =>
        ((p1MobAut (p1hfC T a y)).d (p1NGl stdCutoff a (p1bxPre (ηA x₂)) y)).comp (ΩP y))
        (Ξ' := fun y : S2 => (X.G (p1Mob (p1hfC T a y) (p1NGl stdCutoff a (p1bxPre (ηA x₁)) y))
          (p1Mob (p1hfC T a y) (p1NGl stdCutoff a (p1bxPre (ηA x₂)) y))).comp (ΞP y))
        (fun z hz => ?_) fun w hw => ?_) y
      · have k := k7.P z hz
        rw [p1buc6_Pm1 h0, p1buc6_Pm1 h0, ← G.tP h0 z hz] at k
        exact k
      · have k := k7.M w hw
        rw [p1buc6_Mm1 h0, p1buc6_Mm1 h0, ← G.tM h0 w hw, hr.conj h0, k9] at k
        exact k
    refine Eq.trans key ?_
    exact congrArg₂ (fun p q : S2 => (X.G p q).comp (ΞP y)) (hc y) (hv y)

/-! ## 2. The bundle over `W` -/

/-- **The forms on the two sides are anti-linear** if the form on the object is. -/
lemma P1kwRd.anti {η : Section E2 twoSpheres} (ha : ‖a‖ < 1 / 2) {ζ : Form E2 α.dom}
    {ΩP ΩM : Form E2 sphere3} (h : P1kwRd T l a η α ζ ΩP ΩM)
    (hanti : ∀ y, ζ y ∈ α.dom.antiLinearForms jStd (α.u y) y) :
    (∀ z ∈ p1bxWp a, ΩP z ∈ sphere3.antiLinearForms jStd (p1bucPm a (p1bxPre η) z) z) ∧
      ∀ w ∈ p1bxWm a, ΩM w ∈ sphere3.antiLinearForms jStd (p1bucMm a (p1bxPre η) w) w := by
  by_cases h0 : a = 0
  · obtain ⟨hz, φ, k1, k2⟩ := h.zero h0
    have key : ∀ y : S2 ⊕ S2, φ.pullbackForm ζ y ∈
        (p1NDomM _ hz).antiLinearForms jStd (p1Mob (T.c y) (p1bxPre η y)) y := fun y => by
      have k := φ.pullbackForm_mem jStd (x := y) (hanti (φ.φ y))
      rwa [k1 y] at k
    refine ⟨fun z _ => ?_, fun w _ => ?_⟩
    · rw [p1buc6_mfar (Or.inl h0)]
      have k := key (Sum.inl z)
      rw [k2 (Sum.inl z)] at k
      exact p1kw_d_anti' (T.c (Sum.inl z)) (p1kw_anti_iff.2 fun v =>
        (NodalSurface.mem_antiLinearForms _ _).1 k v)
    · rw [p1buc6_mfar' ha (p1bxPre_inr_source _ w) (Or.inl h0)]
      have k := key (Sum.inr w)
      rw [k2 (Sum.inr w)] at k
      exact p1kw_d_anti' (T.c (Sum.inr w)) (p1kw_anti_iff.2 fun v =>
        (NodalSurface.mem_antiLinearForms _ _).1 k v)
  · obtain ⟨hQ, φ, k1, k2⟩ := h.ne h0
    have key : ∀ y : S2, ΩP y ∈ sphere3.antiLinearForms jStd
        (p1NGl stdCutoff a (p1bxPre η) y) y := fun y => by
      have k := φ.pullbackForm_mem jStd (x := y) (hanti (φ.φ y))
      rw [k1 y, k2 y] at k
      exact p1kw_d_anti' (p1hfC T a y) (p1kw_anti_iff.2 fun v =>
        (NodalSurface.mem_antiLinearForms _ _).1 k v)
    refine ⟨fun z _ => by rw [p1buc6_Pm1 h0]; exact key z, fun w _ => ?_⟩
    rw [p1buc6_Mm1 h0, h.conj h0]
    exact p1kw_pull_anti (key (t4kI a w))

/-- **A form of the bundle over `W`, on the two sides of the neck.** -/
theorem p1kw_own_out {η : Section E2 twoSpheres} (ha : ‖a‖ < 1 / 2) {w : (ntFib C) 0}
    {ζ : Form E2 α.dom} (h : P1kaOut C T l a η w α ζ) : ∃ (F : Form E2 twoSpheres)
      (ΩP ΩM : Form E2 sphere3), IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) ∧
        repC (F : Form E2 sphTree2.X) w.1 ∧ p1bxWP a η F = ΩP ∧ p1bxWM a η F = ΩM ∧
          P1kwRd T l a η α ζ ΩP ΩM := by
  by_cases h0 : a = 0
  · obtain ⟨hz, F, k1, k2, k3⟩ := h.zero h0
    refine ⟨F, _, _, k1, k2, rfl, rfl, fun _ => ⟨hz, ?_⟩, fun h => absurd h0 h,
      fun h => absurd h0 h⟩
    have e : p1byTwo (p1bxWP a η F) (p1bxWM a η F) = p1bucOm η F := by
      refine funext fun y => ?_
      rcases y with y | y
      · change p1bxWP a η F y = _
        rw [p1buc6_WP ha, p1buc6_far (Or.inl h0)]
      · change p1bxWM a η F y = _
        rw [p1buc6_WM ha, p1buc6_far' ha (p1bxPre_inr_source _ y) (Or.inl h0)]
    rw [e]; exact k3
  · obtain ⟨hQ, F, k1, k2, k3⟩ := h.ne h0
    refine ⟨F, _, _, k1, k2, rfl, rfl, fun h => absurd h h0, fun _ => ⟨hQ, ?_⟩, fun _ => ?_⟩
    · rw [p1buc6_WP ha]; exact k3
    · rw [p1buc6_WM ha, p1buc6_WP ha, p1buc6_Mf1 h0]

/-- **The converse.** -/
theorem p1kw_own_in {η : Section E2 twoSpheres} (ha : ‖a‖ < 1 / 2) {w : (ntFib C) 0}
    (haut : ∀ g g' : α.Iso α, g = g') {ζ : Form E2 α.dom} {F : Form E2 twoSpheres}
    {ΩP ΩM : Form E2 sphere3} (hr : repC (F : Form E2 sphTree2.X) w.1)
    (h : P1kwRd T l a η α ζ ΩP ΩM) (hP : p1bxWP a η F = ΩP) (hM : p1bxWM a η F = ΩM) :
    P1kaInt C T l a η w α ζ := by
  subst hP hM
  refine ⟨fun h0 => ?_, fun h0 => ?_⟩
  · obtain ⟨hz, k⟩ := h.zero h0
    refine ⟨hz, F, hr, ?_⟩
    have e : p1byTwo (p1bxWP a η F) (p1bxWM a η F) = p1bucOm η F := by
      refine funext fun y => ?_
      rcases y with y | y
      · change p1bxWP a η F y = _
        rw [p1buc6_WP ha, p1buc6_far (Or.inl h0)]
      · change p1bxWM a η F y = _
        rw [p1buc6_WM ha, p1buc6_far' ha (p1bxPre_inr_source _ y) (Or.inl h0)]
    rw [e] at k; exact k.int haut
  · obtain ⟨hQ, k⟩ := h.ne h0
    rw [p1buc6_WP ha] at k
    exact ⟨hQ, F, hr, k.int haut⟩

/-! ## 3. Existence and uniqueness -/

/-- A form on a normal form is carried to the object. -/
lemma p1kw_push {Y : NodalSurface 3} {W : Y.S → S2} (φ : Y.Iso α.dom)
    (hφ : ∀ y, α.u (φ.φ y) = W y) (Ω : Form E2 Y)
    (hanti : ∀ y, Ω y ∈ Y.antiLinearForms jStd (W y) y) : ∃ ζ : Form E2 α.dom,
      (∀ x, ζ x ∈ α.dom.antiLinearForms jStd (α.u x) x) ∧ ∀ y, φ.pullbackForm ζ y = Ω y := by
  refine ⟨φ.symm.pullbackForm Ω, fun x => ?_, fun y => ?_⟩
  · have k := φ.symm.pullbackForm_mem jStd (x := x) (hanti (φ.symm.φ x))
    have e : W (φ.symm.φ x) = α.u x := (hφ _).symm.trans (congrArg α.u (φ.φ.apply_symm_apply x))
    rwa [e] at k
  · have e : φ.pullbackForm (φ.symm.pullbackForm Ω) = Ω := by
      rw [← NodalSurface.Iso.pullbackForm_trans]
      exact NodalSurface.Iso.pullbackForm_of_eq_id _ (fun y => φ.φ.symm_apply_apply y) Ω
    exact congrFun e y

include H in
/-- **Every vector over `a = 0` represents a form**, if the object is `V` on the nodal domain. -/
theorem p1kw_rp_exists_zero (h0 : a = 0) (w : (ntFib C) 0)
    (hd : ∀ z, (p1kwU C hA hD T y₀ z, V z) ∈ X.D) (hz : P1NMarkAdm fun i => p1ncZ (l i))
    (φ : (p1NDomM _ hz).Iso α.dom) (hφ : ∀ y, α.u (φ.φ y) = V y) :
    ∃ ζ, P1kwRp C hA hD X T ψ y₀ S l a V w α ζ := by
  obtain ⟨F, k1, k2⟩ := p1kw_exists_full C w
  obtain ⟨ξ, hξ⟩ := H.exists_xi k1
  have hanti : ∀ y : S2 ⊕ S2, (X.G (p1kwU C hA hD T y₀ y) (V y)).comp (ξ y) ∈
      (p1NDomM _ hz).antiLinearForms jStd (V y) y := fun y => by
    rcases y with y | y
    · have k := p1kw_G_anti (X.comp_J _ _ (hd (Sum.inl y)).1) (hξ.inl y).anti
      exact (NodalSurface.mem_antiLinearForms _ _).2 fun v => p1kw_anti_iff.1 k v
    · have k := p1kw_G_anti (X.comp_J _ _ (hd (Sum.inr y)).1) (hξ.inr y).anti
      exact (NodalSurface.mem_antiLinearForms _ _).2 fun v => p1kw_anti_iff.1 k v
  obtain ⟨ζ, k3, k4⟩ := p1kw_push φ hφ _ hanti
  exact ⟨ζ, k3, fun _ => ⟨hz, F, ξ, k1, k2, hξ, φ, hφ, k4⟩, fun h => absurd h0 h⟩

include H in
/-- **Every vector over `a ≠ 0` represents a form**, if the object is `⊕_a V`. -/
theorem p1kw_rp_exists_ne (h0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (hR : 2 * S + 8 ≤ glLength a)
    (w : (ntFib C) 0) (hd : ∀ y, (p1kjGl ψ stdCutoff a (p1kwU C hA hD T y₀) y,
      p1kjGl ψ stdCutoff a V y) ∈ X.D) (hQ : Injective fun i => p1ncQ a (l i))
    (φ : (p1nmSph _ hQ).Iso α.dom) (hφ : ∀ y, α.u (φ.φ y) = p1kjGl ψ stdCutoff a V y) :
    ∃ ζ, P1kwRp C hA hD X T ψ y₀ S l a V w α ζ := by
  obtain ⟨F, k1, k2⟩ := p1kw_exists_full C w
  obtain ⟨ξ, hξ⟩ := H.exists_xi k1
  obtain ⟨Ξ, _, hh⟩ := H.exists_hats hξ ha fun _ => hR
  have hh := (hh.ne h0).1
  have hanti : ∀ y : S2, (X.G (p1kjGl ψ stdCutoff a (p1kwU C hA hD T y₀) y)
      (p1kjGl ψ stdCutoff a V y)).comp (Ξ y) ∈
      (p1nmSph _ hQ).antiLinearForms jStd (p1kjGl ψ stdCutoff a V y) y := fun y => by
    have k := p1kw_G_anti (X.comp_J _ _ (hd y).1) (hh.anti y)
    exact (NodalSurface.mem_antiLinearForms _ _).2 fun v => p1kw_anti_iff.1 k v
  obtain ⟨ζ, k3, k4⟩ := p1kw_push φ hφ _ hanti
  exact ⟨ζ, k3, fun h => absurd h h0, fun _ => ⟨hQ, F, ξ, Ξ, k1, k2, hξ, hh, φ, hφ, k4⟩⟩

include H G in
/-- **The pair `Ω^±` determines the vector of the fibre.** -/
theorem P1kwMem.inj (hC1 : ∀ o, C.A.s0 o = 1) (hs : ‖a‖ < ntSpA1 C) {w w' : (ntFib C) 0}
    {ΩP ΩM : Form E2 sphere3} (h : P1kwMem C hA hD X T ψ y₀ S a x₁ x₂ w ΩP ΩM)
    (h' : P1kwMem C hA hD X T ψ y₀ S a x₁ x₂ w' ΩP ΩM) (e : p1b3Rho C (fun _ => a) 0 w = w)
    (e' : p1b3Rho C (fun _ => a) 0 w' = w') : w = w' := by
  have hS1 : 1 ≤ S := by linarith [H.two]
  obtain ⟨F, ξ, k1, k2, k3, ΞP, ΞM, k4, k5⟩ := h
  obtain ⟨F', ξ', k1', k2', k3', ΞP', ΞM', k4', k5'⟩ := h'
  have t := G.twG H k3 k4
  have t' := G.twG H k3' k4'
  obtain ⟨i1, i2⟩ := k5.inv H G
  obtain ⟨i1', i2'⟩ := k5'.inv H G
  have q1 : ∀ z ∈ p1bxWp a, p1bucPf a (p1bxPre (ηA x₁)) (p1bucOm (ηA x₁) F) z =
      p1bucPf a (p1bxPre (ηA x₁)) (p1bucOm (ηA x₁) F') z := fun z hz => by
    have h2 := t'.P z hz
    rw [i1' z hz, ← i1 z hz] at h2
    exact (t.P z hz).Q_uniq hS1 h2 fun hh => H.invP G hz hh
  have q2 : ∀ w ∈ p1bxWm a, p1bucMf a (p1bxPre (ηA x₁)) (p1bucOm (ηA x₁) F) w =
      p1bucMf a (p1bxPre (ηA x₁)) (p1bucOm (ηA x₁) F') w := fun w hw => by
    have h2 := t'.M w hw
    rw [i2' w hw, ← i2 w hw] at h2
    exact (t.M w hw).Q_uniq hS1 h2 fun hh => H.invM G hw hh
  have hP : p1bxWP a (ηA x₁) F = p1bxWP a (ηA x₁) F' := by
    rw [p1buc6_WP G.half, p1buc6_WP G.half]
    by_cases h0 : a = 0
    · exact funext fun z => q1 z (Or.inl h0)
    · exact p1kw_ext_of_sides ⟨h0, G.half⟩ q1 fun w hw => by
        have := q2 w hw
        rwa [p1buc6_Mf1 h0, p1buc6_Mf1 h0] at this
  have hM : p1bxWM a (ηA x₁) F = p1bxWM a (ηA x₁) F' := by
    rw [p1buc6_WM G.half, p1buc6_WM G.half]
    by_cases h0 : a = 0
    · exact funext fun w => q2 w (Or.inl h0)
    · rw [p1buc6_WP G.half, p1buc6_WP G.half] at hP
      rw [p1buc6_Mf1 h0, p1buc6_Mf1 h0, hP]
  by_cases h0 : a = 0
  · have hu := p1bu1_hU (ηA x₁)
    have hz : ∀ F, p1bxWP a (ηA x₁) F = fun z => p1bucOm (ηA x₁) F (Sum.inl z) := fun F => by
      rw [p1buc6_WP G.half]; exact funext fun z => p1buc6_far (Or.inl h0)
    have hz' : ∀ F, p1bxWM a (ηA x₁) F = fun z => p1bucOm (ηA x₁) F (Sum.inr z) := fun F => by
      rw [p1buc6_WM G.half]
      exact funext fun z => p1buc6_far' G.half (p1bxPre_inr_source _ z) (Or.inl h0)
    have eF : F = F' := by
      refine funext fun y => ?_
      rcases y with y | y
      · rw [hz, hz] at hP
        have k := congrFun hP y
        change (p1bu1M _ y).comp _ = (p1bu1M _ y).comp _ at k
        have kk := fun x => congrArg (fun T : E2 →L[ℝ] E2 => T x) (Ring.inverse_mul_cancel _ (hu y))
        refine ContinuousLinearMap.ext fun v => (kk _).symm.trans (Eq.trans ?_ (kk _))
        exact congrArg (Ring.inverse (p1bu1M (ηA x₁) y) : E2 →L[ℝ] E2)
          (congrArg (fun T : E2 →L[ℝ] E2 => T v) k)
      · rw [hz', hz'] at hM
        have k := congrFun hM y
        change (p1bxKM _ y).comp _ = (p1bxKM _ y).comp _ at k
        rw [← p1buc6_To_KM (ηA x₁) y (F (Sum.inr y)), ← p1buc6_To_KM (ηA x₁) y (F' (Sum.inr y)), k]
    subst eF
    exact Subtype.ext (k2.unique k2')
  · have ha : a ∈ t4kΛ := ⟨h0, G.half⟩
    have e1 : ∀ F, p1bxWP a (ηA x₁) F = (p1bu1TrN ha (ηA x₁) (p1bu1_hU _)).H F := fun F => by
      rw [p1bxWP, dif_pos ha]
    rw [e1, e1] at hP
    have m := p1bz11_BH_rep ha (ηA x₁) (p1bu1_hU _) C hC1 hs k2
    have m' := p1bz11_BH_rep ha (ηA x₁) (p1bu1_hU _) C hC1 hs k2'
    rw [hP] at m
    rw [← e, ← e']
    exact Subtype.ext (m.unique m')

end Obj

end GWMemoir
