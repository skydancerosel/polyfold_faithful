import GWMemoir.P1Kw18
import GWMemoir.P1Kb8

/-!
# The forms of the memoir's bundle on a stable map, with general marked points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, formula (3.9)
and §4.4, for a domain with one node and any position of the three marked points.

The marked points of the nodal sphere are `m`, those of the glued sphere `Qs`.  The gluing, the hat
gluing and `Γ` do not depend on them, so the statements of `GWMemoir.P1Kw15` hold with the same
fibre coordinate.  For the marked points on the ghost sphere they are `p1kbZ l κ`, `p1kbQ a l κ`,
and this is the only place where the modulus `κ` enters.

* **`P1kxRp`**: the vector `w` over `a` represents the form `Γ(⊕_a u, ⊕_a V) ⊕̂_a ξ`;
* `P1kxRd`: the reading of a form on the two sides of the neck; **`P1kxRp.mem`**, **`p1kx_rp_of`**:
  the relation in terms of `GWMemoir.P1kwMem`; `P1kxRd.uniq`: the reading is unique;
* `p1kx_own_out`, `p1kx_own_in`: the same for the bundle over `W`;
* **`p1kx_rp_exists_zero`**, **`p1kx_rp_exists_ne`**: every vector represents a form.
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

section Obj

variable (C : NTChart sphTree2 ntCentre2)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (X : P1kwG) (T : P1hdTw twoSpheres)
  (ψ : OpenPartialHomeomorph S2 E2) (y₀ : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0) (S : ℝ)
  (m : Fin 3 → S22) (Qs : Fin 3 → S2)

local notation "ηA" => p1NEta hA C.δ C.h0 C.hmono hD
local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- **The forms of the memoir's bundle**: the vector `w` over `a` represents the form
`Γ(⊕_a u, ⊕_a V) ⊕̂_a ξ` on the stable map `⊕_a V`, where `ξ` is the form along the centre `u` with
the fibre coordinate `w`. -/
structure P1kxRp (a : ℂ) (V : twoSpheres.S → S2) (w : (ntFib C) 0) {d : ℝ}
    (α : StableMap omS2 3 3 d) (ζ : Form E2 α.dom) : Prop where
  anti : ∀ y, ζ y ∈ α.dom.antiLinearForms jStd (α.u y) y
  zero : a = 0 → ∃ (hz : P1NMarkAdm m) (F ξ : Form E2 twoSpheres), P1kwFull F ∧
    repC (F : Form E2 sphTree2.X) w.1 ∧ P1kwXi C hA hD T ψ y₀ S F ξ ∧
      P1kwOut (p1NDomM _ hz) X (p1kwU C hA hD T y₀) V α ξ ζ
  ne : a ≠ 0 → ∃ (hQ : Injective Qs) (F ξ : Form E2 twoSpheres)
    (Ξ : Form E2 sphere3), P1kwFull F ∧ repC (F : Form E2 sphTree2.X) w.1 ∧
      P1kwXi C hA hD T ψ y₀ S F ξ ∧ P1kwHat ψ a (p1kwU C hA hD T y₀) ξ Ξ ∧
        P1kwOut (p1nmSph _ hQ) X (p1kjGl ψ stdCutoff a (p1kwU C hA hD T y₀))
          (p1kjGl ψ stdCutoff a V) α Ξ ζ

/-- **The reading of a form on the two sides of the neck**, `f^*ζ = dM_T Ω`. -/
structure P1kxRd (a : ℂ) (η : Section E2 twoSpheres) {d : ℝ} (α : StableMap omS2 3 3 d)
    (ζ : Form E2 α.dom) (ΩP ΩM : Form E2 sphere3) : Prop where
  zero : a = 0 → ∃ hz : P1NMarkAdm m,
    P1hnOut (p1NDomM _ hz) T.c (p1bxPre η) α (p1byTwo ΩP ΩM) ζ
  ne : a ≠ 0 → ∃ hQ : Injective Qs,
    P1hnOut (p1nmSph _ hQ) (p1hfC T a) (p1NGl stdCutoff a (p1bxPre η)) α ΩP ζ
  conj : a ≠ 0 → ΩM = zwPull (t4kI a) ΩP

variable {C hA hD X T ψ y₀ S m Qs} {ε : ℝ} {f f' : E2 × E2 × ℝ → E2 →L[ℝ] E2}
  (H : P1kwSt C hA hD X T ψ y₀ S ε f f') {a : ℂ}
  {x₁ x₂ : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0} (G : P1kwGp C hA hD X T ψ y₀ S ε a x₁ x₂)
  (hx : P1kwCx C hA hD T ψ y₀ a x₁) {V : twoSpheres.S → S2} (hy : P1kwCy C hA hD T ψ a V x₂)
  {d : ℝ} {α : StableMap omS2 3 3 d}

include G hx hy in
/-- **A form of the memoir's bundle in terms of `GWMemoir.P1kwMem`.** -/
theorem P1kxRp.mem {w : (ntFib C) 0} {ζ : Form E2 α.dom}
    (h : P1kxRp C hA hD X T ψ y₀ S m Qs a V w α ζ) : ∃ ΩP ΩM : Form E2 sphere3,
      P1kxRd T m Qs a (ηA x₂) α ζ ΩP ΩM ∧ P1kwMem C hA hD X T ψ y₀ S a x₁ x₂ w ΩP ΩM := by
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
      exact congrArg₂ (fun p q : S2 => (X.G p q).comp (ξ (Sum.inl z))) (hc (Sum.inl z)).symm
        (hv (Sum.inl z)).symm
    · rw [p1buc6_mfar' G.half (p1bxPre_inr_source _ z) (Or.inl h0),
        p1buc6_mfar' G.half (p1bxPre_inr_source _ z) (Or.inl h0)]
      refine (p1ka3_d_Di (X := twoSpheres) (c := T.c) (u := p1bxPre (ηA x₂))
        (y := Sum.inr z) _).trans ((k5 (Sum.inr z)).trans ?_)
      exact congrArg₂ (fun p q : S2 => (X.G p q).comp (ξ (Sum.inr z))) (hc (Sum.inr z)).symm
        (hv (Sum.inr z)).symm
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
theorem p1kx_rp_of {w : (ntFib C) 0} {ζ : Form E2 α.dom} {ΩP ΩM : Form E2 sphere3}
    (hanti : ∀ y, ζ y ∈ α.dom.antiLinearForms jStd (α.u y) y)
    (hr : P1kxRd T m Qs a (ηA x₂) α ζ ΩP ΩM) (h : P1kwMem C hA hD X T ψ y₀ S a x₁ x₂ w ΩP ΩM) :
    P1kxRp C hA hD X T ψ y₀ S m Qs a V w α ζ := by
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
      exact congrArg₂ (fun p q : S2 => (X.G p q).comp (ξ (Sum.inl y))) (hc (Sum.inl y))
        (hv (Sum.inl y))
    · have e := k7.M y (Or.inl h0)
      rw [p1buc6_mfar' G.half (p1bxPre_inr_source _ y) (Or.inl h0),
        p1buc6_mfar' G.half (p1bxPre_inr_source _ y) (Or.inl h0)] at e
      refine Eq.trans e ?_
      exact congrArg₂ (fun p q : S2 => (X.G p q).comp (ξ (Sum.inr y))) (hc (Sum.inr y))
        (hv (Sum.inr y))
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
lemma P1kxRd.anti {η : Section E2 twoSpheres} (ha : ‖a‖ < 1 / 2) {ζ : Form E2 α.dom}
    {ΩP ΩM : Form E2 sphere3} (h : P1kxRd T m Qs a η α ζ ΩP ΩM)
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
theorem p1kx_own_out {η : Section E2 twoSpheres} (ha : ‖a‖ < 1 / 2) {w : (ntFib C) 0}
    {ζ : Form E2 α.dom} (h : P1kbOut C T m Qs a η w α ζ) : ∃ (F : Form E2 twoSpheres)
      (ΩP ΩM : Form E2 sphere3), IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) ∧
        repC (F : Form E2 sphTree2.X) w.1 ∧ p1bxWP a η F = ΩP ∧ p1bxWM a η F = ΩM ∧
          P1kxRd T m Qs a η α ζ ΩP ΩM := by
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
theorem p1kx_own_in {η : Section E2 twoSpheres} (ha : ‖a‖ < 1 / 2) {w : (ntFib C) 0}
    (haut : ∀ g g' : α.Iso α, g = g') {ζ : Form E2 α.dom} {F : Form E2 twoSpheres}
    {ΩP ΩM : Form E2 sphere3} (hr : repC (F : Form E2 sphTree2.X) w.1)
    (h : P1kxRd T m Qs a η α ζ ΩP ΩM) (hP : p1bxWP a η F = ΩP) (hM : p1bxWM a η F = ΩM) :
    P1kbInt C T m Qs a η w α ζ := by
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

/-! ## 3. Existence -/

include H in
/-- **Every vector over `a = 0` represents a form**, if the object is `V` on the nodal domain. -/
theorem p1kx_rp_exists_zero (h0 : a = 0) (w : (ntFib C) 0)
    (hd : ∀ z, (p1kwU C hA hD T y₀ z, V z) ∈ X.D) (hz : P1NMarkAdm m)
    (φ : (p1NDomM _ hz).Iso α.dom) (hφ : ∀ y, α.u (φ.φ y) = V y) :
    ∃ ζ, P1kxRp C hA hD X T ψ y₀ S m Qs a V w α ζ := by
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
theorem p1kx_rp_exists_ne (h0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (hR : 2 * S + 8 ≤ glLength a)
    (w : (ntFib C) 0) (hd : ∀ y, (p1kjGl ψ stdCutoff a (p1kwU C hA hD T y₀) y,
      p1kjGl ψ stdCutoff a V y) ∈ X.D) (hQ : Injective Qs)
    (φ : (p1nmSph _ hQ).Iso α.dom) (hφ : ∀ y, α.u (φ.φ y) = p1kjGl ψ stdCutoff a V y) :
    ∃ ζ, P1kxRp C hA hD X T ψ y₀ S m Qs a V w α ζ := by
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

end Obj

section Uniq

variable {T : P1hdTw twoSpheres} {m : Fin 3 → S22} {Qs : Fin 3 → S2} {a : ℂ}
  {η : Section E2 twoSpheres} {d : ℝ} {α : StableMap omS2 3 3 d} (haut : ∀ g g' : α.Iso α, g = g')

include haut in
/-- **The reading of a form is unique.** -/
lemma P1kxRd.uniq {ζ : Form E2 α.dom} {ΩP ΩM ΩP' ΩM' : Form E2 sphere3}
    (h : P1kxRd T m Qs a η α ζ ΩP ΩM) (h' : P1kxRd T m Qs a η α ζ ΩP' ΩM') :
    ΩP = ΩP' ∧ ΩM = ΩM' := by
  have inj : ∀ {c : p1Conf3} {q : S2} {L L' : E2 →L[ℝ] E2},
      ((p1MobAut c).d q).comp L = ((p1MobAut c).d q).comp L' → L = L' := fun {c q L L'} e =>
    ContinuousLinearMap.ext fun v => p1kw_d_inj c q (congrArg (fun T : E2 →L[ℝ] E2 => T v) e)
  by_cases h0 : a = 0
  · obtain ⟨hz, φ, k1, k2⟩ := h.zero h0
    obtain ⟨_, φ', k1', k2'⟩ := h'.zero h0
    obtain rfl := p1kw_iso_uniq haut φ φ' fun y => (k1 y).trans (k1' y).symm
    exact ⟨funext fun z => inj ((k2 (Sum.inl z)).symm.trans (k2' (Sum.inl z))),
      funext fun z => inj ((k2 (Sum.inr z)).symm.trans (k2' (Sum.inr z)))⟩
  · obtain ⟨hz, φ, k1, k2⟩ := h.ne h0
    obtain ⟨_, φ', k1', k2'⟩ := h'.ne h0
    obtain rfl := p1kw_iso_uniq haut φ φ' fun y => (k1 y).trans (k1' y).symm
    have e : ΩP = ΩP' := funext fun z => inj ((k2 z).symm.trans (k2' z))
    exact ⟨e, by rw [h.conj h0, h'.conj h0, e]⟩

end Uniq

end GWMemoir
