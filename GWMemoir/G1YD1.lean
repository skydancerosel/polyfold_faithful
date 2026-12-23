import GWMemoir.TorusBase
import GWMemoir.SaCoreShrink
import GWMemoir.SaSepLevels

/-!
# The quotient of a retract by a discrete group of smooth translations

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2–3.3; 2021 book,
Chapter 9 (descent of M-polyfold structures along local homeomorphisms).

For maps into `Q = E / Λ` the section spaces are divided by the constant sections with values in
`Λ`.  The charts in question are retracts `O ⊆ W₀` (`W = ℂ ⊕ X`, the points are `(p, v)`, `p` a
parameter and `v` a section), and the constants act by `(p, v) ↦ (p, v + λ)`.  This file treats an
arbitrary retract `O` and a subgroup `Γ ⊆ W₀` such that

* the nonzero vectors of `Γ` have norm at least some `r > 0`,
* `Γ` consists of smooth points,
* `O + Γ = O`.

* `G1ydLat W O`: these data; `g1yd_isClosed`: `Γ` is closed.
* `G1ydQ Λ = O / Γ` (the image of `O` in `W₀ / Γ`), Hausdorff, paracompact, second countable if
  `W₀` is; `g1ydP : O → O / Γ`; **`g1ydP_isDescentMap`**, **`g1ydPoly`**: the M-polyfold `O / Γ`;
  **`g1ydP_isLocalScDiffeo`**.
* `g1yd_isScSmoothOn_of_lift`: a map on `O / Γ` is sc-smooth if it is so after composition with
  the projection; **`g1yd_descend_diffeo`**: an sc-diffeomorphism between open sets which respects
  the classes descends.
* `g1ydMulAction`, **`g1ydMulAction_smooth`**: an action of a group by sc-smooth maps on `O`, which
  respects the classes, descends.
* **`g1yd_smul_eq_of_mk`**: if `g` has finite order and `g (x + γ) = g x + γ` for `γ ∈ Γ`, then
  `g [x] = [x]` only if `g x = x`; for a finite group the isotropy groups of `x` and `[x]` agree.
* **`g1yd_tangent_transfer`**: if in addition no `g ≠ 1` has `g x = x`, `Tg = id` on `T_x O`, then
  none has `g [x] = [x]`, `Tg = id` on `T_{[x]} (O / Γ)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology
open Set Function Filter TopologicalSpace
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. The quotient space -/

/-- **A discrete group of smooth translations** which preserves `O ⊆ W₀`. -/
structure G1ydLat (W : ScBanach) (O : Set (W 0)) where
  /-- The group. -/
  Γ : AddSubgroup (W 0)
  sep : ∃ r > 0, ∀ v ∈ Γ, v ≠ 0 → r ≤ ‖v‖
  smooth : ∀ v ∈ Γ, v ∈ W.smooth
  add_mem : ∀ x ∈ O, ∀ v ∈ Γ, x + v ∈ O

section Quot

variable {W : ScBanach} {C O : Set (W 0)} (Λ : G1ydLat W O)

instance g1yd_isClosed : IsClosed (Λ.Γ : Set (W 0)) := by
  obtain ⟨r, hr, hsep⟩ := Λ.sep
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨v, hv, hxv⟩ := Metric.mem_closure_iff.1 hx (r / 2) (half_pos hr)
  by_contra hxn
  have hne : x ≠ v := fun h => hxn (h ▸ hv)
  have hd : 0 < dist x v := dist_pos.2 hne
  obtain ⟨w, hw, hxw⟩ := Metric.mem_closure_iff.1 hx (dist x v) hd
  have hvw : v - w ∈ Λ.Γ := sub_mem hv hw
  have hlt : ‖v - w‖ < r := by
    rw [← dist_eq_norm]
    calc dist v w ≤ dist v x + dist x w := dist_triangle _ _ _
      _ < r / 2 + r / 2 := by rw [dist_comm]; exact add_lt_add hxv (lt_of_lt_of_le hxw hxv.le)
      _ = r := add_halves r
  have hvw0 : v - w = 0 := by
    by_contra h
    exact absurd (hsep _ hvw h) (not_le.2 hlt)
  rw [sub_eq_zero] at hvw0
  rw [hvw0] at hxw
  exact lt_irrefl _ hxw

/-- The image of `O` in `W₀ / Γ`. -/
def g1ydSet : Set (W 0 ⧸ Λ.Γ) := QuotientAddGroup.mk '' O

/-- **The quotient `O / Γ`.** -/
def G1ydQ : Type 1 := ULift.{1} (g1ydSet Λ)

instance : TopologicalSpace (G1ydQ Λ) := inferInstanceAs (TopologicalSpace (ULift.{1} (g1ydSet Λ)))

instance : T2Space (G1ydQ Λ) := inferInstanceAs (T2Space (ULift.{1} (g1ydSet Λ)))

instance : ParacompactSpace (G1ydQ Λ) :=
  inferInstanceAs (ParacompactSpace (ULift.{1} (g1ydSet Λ)))

/-- `O / Γ` is second countable if `W₀` is. -/
theorem g1yd_secondCountable (h : SecondCountableTopology (W 0)) :
    SecondCountableTopology (G1ydQ Λ) := by
  have h1 : SecondCountableTopology (W 0 ⧸ Λ.Γ) :=
    QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.secondCountableTopology
      QuotientAddGroup.isOpenQuotientMap_mk.isOpenMap
  have h2 : SecondCountableTopology (g1ydSet Λ) := inferInstance
  exact (Homeomorph.ulift.{1, 0}).isEmbedding.secondCountableTopology

/-- **The projection** `O → O / Γ`. -/
def g1ydP (a : ULift.{1} O) : G1ydQ Λ :=
  ULift.up ⟨QuotientAddGroup.mk a.down.1, a.down.1, a.down.2, rfl⟩

theorem g1ydP_eq_iff (a b : ULift.{1} O) :
    g1ydP Λ a = g1ydP Λ b ↔ b.down.1 - a.down.1 ∈ Λ.Γ := by
  unfold g1ydP
  refine (ULift.up_inj.trans Subtype.ext_iff).trans (QuotientAddGroup.eq.trans ?_)
  rw [neg_add_eq_sub]

/-- The translation of a point of `O` by `γ ∈ Γ`. -/
def g1ydAdd (a : ULift.{1} O) (γ : Λ.Γ) : ULift.{1} O :=
  ULift.up ⟨a.down.1 + γ.1, Λ.add_mem _ a.down.2 _ γ.2⟩

theorem g1ydAdd_down (a : ULift.{1} O) (γ : Λ.Γ) : (g1ydAdd Λ a γ).down.1 = a.down.1 + γ.1 := rfl

theorem g1ydP_add (a : ULift.{1} O) (γ : Λ.Γ) : g1ydP Λ (g1ydAdd Λ a γ) = g1ydP Λ a := by
  rw [g1ydP_eq_iff, g1ydAdd_down, sub_add_cancel_left]
  exact neg_mem γ.2

theorem g1ydP_eq_iff_exists (a b : ULift.{1} O) :
    g1ydP Λ a = g1ydP Λ b ↔ ∃ γ : Λ.Γ, b = g1ydAdd Λ a γ := by
  refine (g1ydP_eq_iff Λ a b).trans ⟨fun h => ⟨⟨_, h⟩, ULift.ext _ _ (Subtype.ext ?_)⟩, ?_⟩
  · rw [g1ydAdd_down]
    exact (add_sub_cancel _ _).symm
  · rintro ⟨γ, rfl⟩
    rw [g1ydAdd_down, add_sub_cancel_left]
    exact γ.2

theorem g1ydP_surjective : Surjective (g1ydP Λ) := by
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨ULift.up ⟨x, hx⟩, rfl⟩

theorem g1yd_continuous_val : Continuous fun a : ULift.{1} O => a.down.1 :=
  continuous_subtype_val.comp continuous_uliftDown

theorem g1ydP_continuous : Continuous (g1ydP Λ) :=
  continuous_uliftUp.comp ((continuous_quot_mk.comp g1yd_continuous_val).subtype_mk _)

theorem g1ydP_isOpenMap : IsOpenMap (g1ydP Λ) := by
  intro U hU
  obtain ⟨U₁, hU₁, rfl⟩ : ∃ U₁ : Set (W 0), IsOpen U₁ ∧
      (fun a : ULift.{1} O => a.down.1) ⁻¹' U₁ = U :=
    (Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing).isOpen_iff.1 hU
  have e : g1ydP Λ '' ((fun a : ULift.{1} O => a.down.1) ⁻¹' U₁) =
      (fun z : G1ydQ Λ => z.down.1) ⁻¹' (QuotientAddGroup.mk '' U₁) := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.down.1, ha, rfl⟩
    · rintro ⟨u, hu, he⟩
      obtain ⟨a, rfl⟩ := g1ydP_surjective Λ z
      have h1 : -a.down.1 + u ∈ Λ.Γ := QuotientAddGroup.eq.1 he.symm
      have h2 : (g1ydAdd Λ a ⟨_, h1⟩).down.1 = u := by
        rw [g1ydAdd_down]; exact add_neg_cancel_left _ _
      refine ⟨g1ydAdd Λ a ⟨_, h1⟩, ?_, g1ydP_add Λ a _⟩
      change (g1ydAdd Λ a ⟨_, h1⟩).down.1 ∈ U₁
      rw [h2]; exact hu
  rw [e]
  exact (QuotientAddGroup.isOpenMap_coe _ hU₁).preimage
    (continuous_subtype_val.comp continuous_uliftDown)

variable (hO : IsScRetract W C O) (o₀ : O)

/-- The translations by `Γ` are sc-smooth on `O`. -/
theorem g1ydAdd_smooth (γ : Λ.Γ) :
    (saUPolyR hO o₀).IsScSmoothMap (saUPolyR hO o₀) fun a => g1ydAdd Λ a γ :=
  saC_isScSmoothOn_retract hO o₀ hO o₀ isOpen_univ (isScDomain_univ W)
    (isScSmooth_add_const (Λ.smooth _ γ.2) (isScDomain_univ W)) (fun _ _ => trivial) fun _ _ => rfl

/-- **The projection `O → O / Γ` is a descent map.** -/
theorem g1ydP_isDescentMap : (saUPolyR hO o₀).IsDescentMap (g1ydP Λ) := by
  obtain ⟨r, hr, hsep⟩ := Λ.sep
  refine ⟨g1ydP_continuous Λ, g1ydP_isOpenMap Λ, g1ydP_surjective Λ, fun a => ?_,
    fun a b hab => ?_⟩
  · refine ⟨{b | dist b.down.1 a.down.1 < r / 2}, isOpen_lt (continuous_dist.comp
      (g1yd_continuous_val.prodMk continuous_const)) continuous_const, by simp [hr],
      fun b hb b' hb' h => ?_⟩
    have hm := (g1ydP_eq_iff Λ b b').1 h
    have hlt : ‖b'.down.1 - b.down.1‖ < r := by
      rw [← dist_eq_norm]
      have h1 : dist b'.down.1 a.down.1 < r / 2 := hb'
      have h2 : dist b.down.1 a.down.1 < r / 2 := hb
      have h3 := dist_triangle_right b'.down.1 b.down.1 a.down.1
      linarith
    have h0' : b'.down.1 - b.down.1 = 0 := by
      by_contra hne
      exact absurd (hsep _ hm hne) (not_le.2 hlt)
    exact ULift.ext _ _ (Subtype.ext (sub_eq_zero.1 h0').symm)
  · obtain ⟨γ, rfl⟩ := (g1ydP_eq_iff_exists Λ a b).1 hab
    exact ⟨univ, fun y => g1ydAdd Λ y γ, isOpen_univ, trivial, g1ydAdd_smooth Λ hO o₀ γ, rfl,
      fun y _ => g1ydP_add Λ y γ⟩

/-- **The M-polyfold `O / Γ`.** -/
def g1ydPoly : MPolyfold (G1ydQ Λ) := MPolyfold.descend (g1ydP_isDescentMap Λ hO o₀)

/-- **The projection `O → O / Γ` is a local sc-diffeomorphism.** -/
theorem g1ydP_isLocalScDiffeo :
    (saUPolyR hO o₀).IsLocalScDiffeo (g1ydPoly Λ hO o₀) (g1ydP Λ) :=
  MPolyfold.isLocalScDiffeo_descend (g1ydP_isDescentMap Λ hO o₀)

theorem g1ydP_smooth : (saUPolyR hO o₀).IsScSmoothMap (g1ydPoly Λ hO o₀) (g1ydP Λ) :=
  (g1ydP_isLocalScDiffeo Λ hO o₀).isScSmoothMap

end Quot

/-! ## 2. Maps out of a quotient -/

section Lift

universe u v w

variable {A : Type u} [TopologicalSpace A] [T2Space A] [ParacompactSpace A] {PA : MPolyfold A}
  {Z : Type v} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] {PZ : MPolyfold Z}
  {B : Type w} [TopologicalSpace B] [T2Space B] [ParacompactSpace B] {PB : MPolyfold B}
  {p : A → Z}

/-- **Sc-smoothness is tested after a local sc-diffeomorphism**: `G` is sc-smooth on the open set
`U` if every `z ∈ U` is `p a` with `G ∘ p` sc-smooth near `a`. -/
theorem g1yd_isScSmoothOn_of_lift (hp : PA.IsLocalScDiffeo PZ p) {G : Z → B} {U : Set Z}
    (hU : IsOpen U) (h : ∀ z ∈ U, ∃ a, p a = z ∧ ∃ N : Set A, a ∈ N ∧
      PA.IsScSmoothOn PB (G ∘ p) N) : PZ.IsScSmoothOn PB G U := by
  refine MPolyfold.IsScSmoothOn.of_locally hU fun z hz => ?_
  obtain ⟨a, rfl, N, haN, hN⟩ := h z hz
  obtain ⟨V, V', g, haV, hVN, hd⟩ := hp.exists_isScDiffeoOn_subset
    (hN.isOpen.inter (hU.preimage hp.isLocalHomeomorph.continuous)) ⟨haN, hz⟩
  refine ⟨V', hd.isOpen_target, hd.mapsTo haV, fun y hy => ?_, ?_⟩
  · have := (hVN (hd.mapsTo_inv hy)).2
    rwa [mem_preimage, hd.right_inv y hy] at this
  · refine (MPolyfold.IsScSmoothOn.comp hN hd.isScSmoothOn_inv
      fun y hy => (hVN (hd.mapsTo_inv hy)).1).congr fun y hy => ?_
    change G (p (g y)) = G y
    rw [hd.right_inv y hy]

/-- A map on `Z` is sc-smooth if its composition with a surjective local sc-diffeomorphism is. -/
theorem g1yd_isScSmoothMap_of_lift (hp : PA.IsLocalScDiffeo PZ p) (hs : Surjective p) {G : Z → B}
    (h : PA.IsScSmoothMap PB (G ∘ p)) : PZ.IsScSmoothMap PB G :=
  g1yd_isScSmoothOn_of_lift hp isOpen_univ fun z _ =>
    let ⟨a, ha⟩ := hs z
    ⟨a, ha, univ, trivial, h⟩

/-- **An sc-diffeomorphism which respects the classes descends**: `f : U → V` with inverse `g`,
`p a = p a' ↔ q (f a) = q (f a')` on `U`, for surjective local sc-diffeomorphisms `p`, `q`. -/
theorem g1yd_descend_diffeo {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y]
    {PY : MPolyfold Y} {q : B → Y} [Nonempty A] [Nonempty B] (hp : PA.IsLocalScDiffeo PZ p)
    (hq : PB.IsLocalScDiffeo PY q) {f : A → B} {g : B → A} {U : Set A} {V : Set B}
    (h : PA.IsScDiffeoOn PB f g U V)
    (hf : ∀ a ∈ U, ∀ a' ∈ U, p a = p a' ↔ q (f a) = q (f a')) :
    ∃ (F : Z → Y) (G : Y → Z), PZ.IsScDiffeoOn PY F G (p '' U) (q '' V) ∧
      (∀ a ∈ U, F (p a) = q (f a)) ∧ ∀ b ∈ V, G (q b) = p (g b) := by
  classical
  let s : Z → A := fun z => if h : ∃ a ∈ U, p a = z then h.choose else Classical.arbitrary A
  let t : Y → B := fun y => if h : ∃ b ∈ V, q b = y then h.choose else Classical.arbitrary B
  have hs : ∀ a ∈ U, s (p a) ∈ U ∧ p (s (p a)) = p a := fun a ha => by
    have h1 : ∃ a' ∈ U, p a' = p a := ⟨a, ha, rfl⟩
    have e : s (p a) = h1.choose := dif_pos h1
    rw [e]
    exact h1.choose_spec
  have ht : ∀ b ∈ V, t (q b) ∈ V ∧ q (t (q b)) = q b := fun b hb => by
    have h1 : ∃ b' ∈ V, q b' = q b := ⟨b, hb, rfl⟩
    have e : t (q b) = h1.choose := dif_pos h1
    rw [e]
    exact h1.choose_spec
  have hg : ∀ b ∈ V, ∀ b' ∈ V, q b = q b' → p (g b) = p (g b') := fun b hb b' hb' e =>
    (hf _ (h.mapsTo_inv hb) _ (h.mapsTo_inv hb')).2 (by
      rw [h.right_inv b hb, h.right_inv b' hb', e])
  have hF : ∀ a ∈ U, q (f (s (p a))) = q (f a) := fun a ha =>
    (hf _ (hs a ha).1 _ ha).1 (hs a ha).2
  have hG : ∀ b ∈ V, p (g (t (q b))) = p (g b) := fun b hb =>
    hg _ (ht b hb).1 _ hb (ht b hb).2
  refine ⟨fun z => q (f (s z)), fun y => p (g (t y)), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hF, hG⟩
  · refine g1yd_isScSmoothOn_of_lift hp (hp.isOpenMap _ h.isOpen_source) ?_
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨a, rfl, U, ha, ?_⟩
    exact (MPolyfold.IsScSmoothOn.comp hq.isScSmoothMap h.isScSmoothOn
      (mapsTo_univ _ _)).congr fun a ha => (hF a ha).symm
  · refine g1yd_isScSmoothOn_of_lift hq (hq.isOpenMap _ h.isOpen_target) ?_
    rintro _ ⟨b, hb, rfl⟩
    refine ⟨b, rfl, V, hb, ?_⟩
    exact (MPolyfold.IsScSmoothOn.comp hp.isScSmoothMap h.isScSmoothOn_inv
      (mapsTo_univ _ _)).congr fun b hb => (hG b hb).symm
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨f a, h.mapsTo ha, (hF a ha).symm⟩
  · rintro _ ⟨b, hb, rfl⟩
    exact ⟨g b, h.mapsTo_inv hb, (hG b hb).symm⟩
  · rintro _ ⟨a, ha, rfl⟩
    rw [hF a ha, hG _ (h.mapsTo ha), h.left_inv a ha]
  · rintro _ ⟨b, hb, rfl⟩
    rw [hG b hb, hF _ (h.mapsTo_inv hb), h.right_inv b hb]

end Lift

/-! ## 3. Group actions on the quotient -/

section Act

variable {W : ScBanach} {C O : Set (W 0)} (Λ : G1ydLat W O) {G : Type*} [Group G]
  [MulAction G (ULift.{1} O)]

/-- The action respects the classes modulo `Γ`. -/
def G1ydResp (G : Type*) [Group G] [MulAction G (ULift.{1} O)] : Prop :=
  ∀ (g : G) (a b : ULift.{1} O), g1ydP Λ a = g1ydP Λ b → g1ydP Λ (g • a) = g1ydP Λ (g • b)

variable {Λ} in
/-- If `g (x + γ) = g x + γ` for `γ ∈ Γ`, the action respects the classes. -/
theorem g1ydResp_of_add (h : ∀ (g : G) (a : ULift.{1} O) (γ : Λ.Γ),
    g • g1ydAdd Λ a γ = g1ydAdd Λ (g • a) γ) : G1ydResp Λ G := fun g a b hab => by
  obtain ⟨γ, rfl⟩ := (g1ydP_eq_iff_exists Λ a b).1 hab
  rw [h, g1ydP_add]

/-- The map `[x] ↦ [g x]`. -/
def g1ydSmul (g : G) (z : G1ydQ Λ) : G1ydQ Λ := g1ydP Λ (g • (g1ydP_surjective Λ z).choose)

variable {Λ} in
theorem g1ydSmul_mk (h : G1ydResp Λ G) (g : G) (a : ULift.{1} O) :
    g1ydSmul Λ g (g1ydP Λ a) = g1ydP Λ (g • a) :=
  h g _ _ (g1ydP_surjective Λ (g1ydP Λ a)).choose_spec

variable {Λ} in
/-- **The descended action** on `O / Γ`. -/
@[instance_reducible] def g1ydMulAction (h : G1ydResp Λ G) : MulAction G (G1ydQ Λ) where
  smul := g1ydSmul Λ
  one_smul z := by
    obtain ⟨a, rfl⟩ := g1ydP_surjective Λ z
    exact (g1ydSmul_mk h 1 a).trans (by rw [one_smul])
  mul_smul g g' z := by
    obtain ⟨a, rfl⟩ := g1ydP_surjective Λ z
    refine (g1ydSmul_mk h (g * g') a).trans ?_
    change _ = g1ydSmul Λ g (g1ydSmul Λ g' (g1ydP Λ a))
    rw [g1ydSmul_mk h, g1ydSmul_mk h, mul_smul]

variable {Λ} (hO : IsScRetract W C O) (o₀ : O)

/-- **The descended action is sc-smooth.** -/
theorem g1ydMulAction_smooth (h : G1ydResp Λ G)
    (hs : ∀ g : G, (saUPolyR hO o₀).IsScSmoothMap (saUPolyR hO o₀) fun a => g • a) (g : G) :
    (g1ydPoly Λ hO o₀).IsScSmoothMap (g1ydPoly Λ hO o₀) (g1ydSmul Λ g) := by
  refine g1yd_isScSmoothMap_of_lift (g1ydP_isLocalScDiffeo Λ hO o₀) (g1ydP_surjective Λ) ?_
  have e : g1ydSmul Λ g ∘ g1ydP Λ = g1ydP Λ ∘ fun a => g • a := funext fun a => g1ydSmul_mk h g a
  rw [e]
  exact (g1ydP_smooth Λ hO o₀).comp (hs g)

/-- **An element of finite order which commutes with the translations and fixes `[x]` fixes `x`**:
if `g x = x + γ` then `x = g^n x = x + n γ`, so `γ = 0`. -/
theorem g1yd_smul_eq_of_mk (h : ∀ (g : G) (a : ULift.{1} O) (γ : Λ.Γ),
    g • g1ydAdd Λ a γ = g1ydAdd Λ (g • a) γ) (g : G) (hf : IsOfFinOrder g) (a : ULift.{1} O)
    (hg : g1ydP Λ (g • a) = g1ydP Λ a) : g • a = a := by
  obtain ⟨γ, hγ⟩ := (g1ydP_eq_iff_exists Λ a (g • a)).1 hg.symm
  have key : ∀ n : ℕ, (g ^ n • a).down.1 = a.down.1 + n • γ.1 := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_smul, zero_smul, add_zero]
    | succ n ih =>
      have e : g ^ n • a = g1ydAdd Λ a (n • γ) := ULift.ext _ _ (Subtype.ext (by
        rw [ih, g1ydAdd_down]; rfl))
      rw [pow_succ', mul_smul, e, h, hγ, g1ydAdd_down, g1ydAdd_down, succ_nsmul', ← add_assoc]
      rfl
  have h1 := key (orderOf g)
  rw [pow_orderOf_eq_one, one_smul, left_eq_add] at h1
  have h2 : (orderOf g : ℝ) • γ.1 = 0 := by rw [Nat.cast_smul_eq_nsmul]; exact h1
  have h3 : γ.1 = 0 := (smul_eq_zero.1 h2).resolve_left
    (Nat.cast_ne_zero.2 hf.orderOf_pos.ne')
  rw [hγ]
  exact ULift.ext _ _ (Subtype.ext (by rw [g1ydAdd_down, h3, add_zero]))

/-- **Tangent-faithfulness passes to the quotient.**  Let `G` act on `O` by
sc-smooth maps commuting with the translations by `Γ`.  If at the smooth point `x` only `g = 1`
satisfies `g x = x` and `Tg = id` on `T_x O`, then at `[x]` only `g = 1`, among the elements of
finite order, satisfies `g [x] = [x]` and `Tg = id` on `T_{[x]} (O / Γ)`. -/
theorem g1yd_tangent_transfer (h : ∀ (g : G) (a : ULift.{1} O) (γ : Λ.Γ),
      g • g1ydAdd Λ a γ = g1ydAdd Λ (g • a) γ)
    (hs : ∀ g : G, (saUPolyR hO o₀).IsScSmoothMap (saUPolyR hO o₀) fun a => g • a)
    (hs' : ∀ g : G, (g1ydPoly Λ hO o₀).IsScSmoothMap (g1ydPoly Λ hO o₀) (g1ydSmul Λ g))
    (x : (saUPolyR hO o₀).Level 1) (y : (g1ydPoly Λ hO o₀).Level 1)
    (hxy : g1ydP Λ ((saUPolyR hO o₀).levelVal 1 x) = (g1ydPoly Λ hO o₀).levelVal 1 y)
    (hx : ∀ g : G, g • (saUPolyR hO o₀).levelVal 1 x = (saUPolyR hO o₀).levelVal 1 x →
      (∀ v ∈ (saUPolyR hO o₀).tangentFiber x, MPolyfold.tangentMap (hs g) v = v) → g = 1)
    (g : G) (hf : IsOfFinOrder g) (hg : g1ydSmul Λ g ((g1ydPoly Λ hO o₀).levelVal 1 y) =
      (g1ydPoly Λ hO o₀).levelVal 1 y)
    (hT : ∀ v ∈ (g1ydPoly Λ hO o₀).tangentFiber y, MPolyfold.tangentMap (hs' g) v = v) :
    g = 1 := by
  have hR := g1ydResp_of_add h
  have hp := g1ydP_isLocalScDiffeo Λ hO o₀
  rw [← hxy, g1ydSmul_mk hR] at hg
  have hgx := g1yd_smul_eq_of_mk h g hf _ hg
  refine hx g hgx fun v hv => ?_
  have hTv := (hp.bijOn_tangentFiber x y hxy).mapsTo hv
  have hgv : MPolyfold.tangentMap (hs g) v ∈ (saUPolyR hO o₀).tangentFiber x := by
    refine MPolyfold.level_ext ?_
    rw [MPolyfold.levelVal_tangentProj_tangentMap,
      show (saUPolyR hO o₀).tangentProj v = x from hv]
    exact hgx
  refine hp.injOn_tangentFiber x hgv hv ?_
  have e1 := congrFun (MPolyfold.tangentMap_comp hp.isScSmoothMap (hs g)) v
  have e2 := congrFun (MPolyfold.tangentMap_comp (hs' g) hp.isScSmoothMap) v
  have e3 : g1ydSmul Λ g ∘ g1ydP Λ = g1ydP Λ ∘ fun a => g • a := funext fun a => g1ydSmul_mk hR g a
  have e4 : MPolyfold.tangentMap ((hs' g).comp hp.isScSmoothMap) v =
      MPolyfold.tangentMap (hp.isScSmoothMap.comp (hs g)) v := by congr 1
  exact (e1.symm.trans (e4.symm.trans e2)).trans (hT _ hTv)

end Act

end GWMemoir
