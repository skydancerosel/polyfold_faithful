import GWMemoir.P1Ky9
import GWMemoir.P1Kx1
import GWMemoir.P1Kd4

/-!
# The memoir's bundle at a chain of three spheres: the relation on the glued surface

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9, formula (3.9)
and §4.4, for two nodes.

* `P1kyRp`: the forms `Γ(⊕_a u, ⊕_a V) ⊕̂_a ξ` of the memoir's bundle, in the four cases for
  `a = (a₁, a₂)`;
* `P1kyRd`: a form on a stable map, read on the three spheres;
* **`P1kyRp.mem`**, **`p1ky_rp_of`**: the relation is the relation `P1kyRl` on the three spheres.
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

/-! ## 1. The relations -/

section Def

variable (C : NTChart chain3 ntCentre3) (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1) (X : P1kwG) (T : P1hdTw chain3.X) (τ : Equiv.Perm (Fin 3))
  (ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2) (y₀ : (ntEuSc C) 0) (S₁ S₂ : ℝ)

local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- **The forms of the memoir's bundle**: the vector `w` over `a = (a₁, a₂)` represents the form
`Γ(⊕_a u, ⊕_a V) ⊕̂_a ξ` on the stable map `⊕_a V`, where `ξ` is the form along the centre `u` with
the fibre coordinate `w`.  The surface, the glued maps `N.gl u`, `N.gl V` and the hat gluing `N.hat`
are those of the case of `a`, see `GWMemoir.P1kyNa`: no gluing for `a = 0`, one gluing if one of the
parameters is `0`, and both gluings otherwise. -/
structure P1kyRp (a : ℂ × ℂ) (V : chain3.X.S → S2) (w : (ntFib C) 0) {d : ℝ}
    (α : StableMap omS2 3 3 d) (ζ : Form E2 α.dom) : Prop where
  anti : ∀ y, ζ y ∈ α.dom.antiLinearForms jStd (α.u y) y
  ex : ∃ N, P1kyNa T τ ψ₁ ψ₂ a N ∧ ∃ (F ξ : Form E2 chain3.X) (Ξ : Form E2 N.Y), P1kyFull F ∧
    repC F w.1 ∧ P1kyXi C hσ h1 T ψ₁ ψ₂ y₀ S₁ S₂ F ξ ∧ N.hat (p1kyCen C T y₀) ξ Ξ ∧
      P1kwOut N.Y X (N.gl (p1kyCen C T y₀)) (N.gl V) α Ξ ζ

/-- **The reading of a form on the three spheres**, `f^*ζ = dM_T Ω`. -/
structure P1kyRd (a : ℂ × ℂ) (U : chain3.X.S → S2) {d : ℝ} (α : StableMap omS2 3 3 d)
    (ζ : Form E2 α.dom) (Ω : Form E2 chain3.X) : Prop where
  cpt : P1kyCpt a Ω
  ex : ∃ N, P1kyNa T τ ψ₁ ψ₂ a N ∧ P1hnOut N.Y N.c (N.G U) α (N.tf Ω) ζ

/-- **The same map**: `M_T ⊕_a exp(η_x) = ⊕_a V`. -/
def P1kySm (a : ℂ × ℂ) (V : chain3.X.S → S2) (x : (ntEuSc C) 0) : Prop :=
  ∀ N, P1kyNa T τ ψ₁ ψ₂ a N → ∀ y, p1Mob (N.c y) (N.G (p1kyU C x) y) = N.gl V y

/-- **The conditions at one point** `(a, V)` with the sections `x₁` of the glued centre and `x₂` of
the glued map. -/
structure P1kyHy (ε₁ ε₂ : ℝ) (a : ℂ × ℂ) (x₁ x₂ : (ntEuSc C) 0) (V : chain3.X.S → S2) : Prop where
  lg : P1kyLg a
  cx : P1kyCx C hσ h1 T ψ₁ ψ₂ y₀ a x₁
  tg : P1kyTg T a
  g₁ : P1kwGp (p1bucC1 C h1) (p1csA1_isStdNeck C) (p1ccD1 C) X (p1hhT1 T) ψ₁ (p1ccOA hσ 0 y₀) S₁
    ε₁ a.1 (p1ccOA hσ 0 x₁) (p1ccOA hσ 0 x₂)
  g₂ : P1kwGp (p1bucC2 C h1) (p1csA2_isStdNeck C) (p1ccD2 C) X (p1hhT2 T) ψ₂ (p1ccPB h1 y₀) S₂
    ε₂ a.2 (p1ccPB h1 x₁) (p1ccPB h1 x₂)
  g₃ : ∀ z, -1 / 2 ≤ p1nsHt z →
    (p1Mob ((p1hhT2 T).c (Sum.inl z)) (p1cgCmp (p1kyU C y₀) 1 (gwIso_R z)),
      p1Mob ((p1hhT2 T).c (Sum.inl z)) (p1cgCmp (p1kyU C x₂) 1 (gwIso_R z))) ∈ X.D
  cen : P1kySm C T τ ψ₁ ψ₂ a (p1kyCen C T y₀) x₁
  map : P1kySm C T τ ψ₁ ψ₂ a V x₂

end Def

/-! ## 2. The condition with `Γ`, on the surface and on the three spheres -/

section Gm

/-- **`dM_T Ω = Γ Θ`** on the parts of the three spheres which are used. -/
structure P1kyGm (X : P1kwG) (T : P1hdTw chain3.X) (a : ℂ × ℂ) (U₁ U₂ : chain3.X.S → S2)
    (Θ Ω : Form E2 chain3.X) : Prop where
  A : ∀ z ∈ p1bxWp a.1, ((p1MobAut ((p1hhT1 T).c (Sum.inl z))).d (p1bucPm a.1 (p1cgW1 U₂) z)).comp
    (p1byCmp 0 Ω z) = (X.G (p1Mob ((p1hhT1 T).c (Sum.inl z)) (p1bucPm a.1 (p1cgW1 U₁) z))
      (p1Mob ((p1hhT1 T).c (Sum.inl z)) (p1bucPm a.1 (p1cgW1 U₂) z))).comp (p1byCmp 0 Θ z)
  B₁ : ∀ w ∈ p1bxWm a.1, -1 / 2 ≤ p1nsHt w →
    ((p1MobAut ((p1hhT1 T).c (Sum.inr w))).d (p1bucMm a.1 (p1cgW1 U₂) w)).comp (p1byCmp 1 Ω w) =
      (X.G (p1Mob ((p1hhT1 T).c (Sum.inr w)) (p1bucMm a.1 (p1cgW1 U₁) w))
        (p1Mob ((p1hhT1 T).c (Sum.inr w)) (p1bucMm a.1 (p1cgW1 U₂) w))).comp (p1byCmp 1 Θ w)
  B₂ : ∀ z ∈ p1bxWp a.2, -1 / 2 ≤ p1nsHt z →
    ((p1MobAut ((p1hhT2 T).c (Sum.inl z))).d (p1bucPm a.2 (p1cgW2 U₂) z)).comp
      (p1byRot (p1byCmp 1 Ω) z) =
      (X.G (p1Mob ((p1hhT2 T).c (Sum.inl z)) (p1bucPm a.2 (p1cgW2 U₁) z))
        (p1Mob ((p1hhT2 T).c (Sum.inl z)) (p1bucPm a.2 (p1cgW2 U₂) z))).comp
          (p1byRot (p1byCmp 1 Θ) z)
  C : ∀ w ∈ p1bxWm a.2, ((p1MobAut ((p1hhT2 T).c (Sum.inr w))).d (p1bucMm a.2 (p1cgW2 U₂) w)).comp
    (p1byCmp 2 Ω w) = (X.G (p1Mob ((p1hhT2 T).c (Sum.inr w)) (p1bucMm a.2 (p1cgW2 U₁) w))
      (p1Mob ((p1hhT2 T).c (Sum.inr w)) (p1bucMm a.2 (p1cgW2 U₂) w))).comp (p1byCmp 2 Θ w)

variable {X : P1kwG} {T : P1hdTw chain3.X} {S₁ S₂ : ℝ} {N₁ N₂ : E2 → E2 →L[ℝ] E2} {a : ℂ × ℂ}
  {U₁ U₂ : chain3.X.S → S2} {Q Θ Ω : Form E2 chain3.X}

lemma P1kyTw.rel (t : P1kyTw T S₁ N₁ S₂ N₂ a U₁ Q Θ) (g : P1kyGm X T a U₁ U₂ Θ Ω) :
    P1kyRel X T S₁ N₁ S₂ N₂ a U₁ U₂ Q Ω :=
  ⟨fun z hz => ⟨_, t.A z hz, g.A z hz⟩, fun w hw hh => ⟨_, t.B₁ w hw hh, g.B₁ w hw hh⟩,
    fun z hz hh => ⟨_, t.B₂ z hz hh, g.B₂ z hz hh⟩, fun w hw => ⟨_, t.C w hw, g.C w hw⟩⟩

lemma P1kyRel.gm (hS₁ : 1 ≤ S₁) (hS₂ : 1 ≤ S₂) (r : P1kyRel X T S₁ N₁ S₂ N₂ a U₁ U₂ Q Ω)
    (t : P1kyTw T S₁ N₁ S₂ N₂ a U₁ Q Θ) : P1kyGm X T a U₁ U₂ Θ Ω := by
  refine ⟨fun z hz => ?_, fun w hw hh => ?_, fun z hz hh => ?_, fun w hw => ?_⟩
  · obtain ⟨Ξ, k1, k2⟩ := r.A z hz
    rw [k2, k1.xi_uniq hS₁ (t.A z hz)]
  · obtain ⟨Ξ, k1, k2⟩ := r.B₁ w hw hh
    rw [k2, k1.xi_uniq hS₁ (t.B₁ w hw hh)]
  · obtain ⟨Ξ, k1, k2⟩ := r.B₂ z hz hh
    rw [k2, k1.xi_uniq hS₂ (t.B₂ z hz hh)]
  · obtain ⟨Ξ, k1, k2⟩ := r.C w hw
    rw [k2, k1.xi_uniq hS₂ (t.C w hw)]

/-- The two sides at a point of the surface, after the map of a sphere. -/
lemma p1ky_gmY {c c' : p1Conf3} {p p' q q' : S2} (ec : c = c') (ep : p = p') (eq : q = q')
    (Ω Ξ δ : E2 →L[ℝ] E2) :
    ((((p1MobAut c).d q).comp Ω).comp δ = ((p1MobAut c').d q').comp (Ω.comp δ)) ∧
      ((X.G (p1Mob c p) (p1Mob c q)).comp Ξ).comp δ =
        (X.G (p1Mob c' p') (p1Mob c' q')).comp (Ξ.comp δ) := by
  subst ec ep eq; exact ⟨rfl, rfl⟩

variable {τ : Equiv.Perm (Fin 3)} {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2} {N : P1kyNf}
  (L : P1kyLg a) (h : P1kyNa T τ ψ₁ ψ₂ a N) (H : P1kyTg T a)
  (hB₁ : ∀ w, p1cgCmp U₁ 1 w ∈ (φp).source) (hC₁ : ∀ w, p1cgCmp U₁ 2 w ∈ (φp).source)
  (hB₂ : ∀ w, p1cgCmp U₂ 1 w ∈ (φp).source) (hC₂ : ∀ w, p1cgCmp U₂ 2 w ∈ (φp).source)
  {Ω' Ξ : Form E2 N.Y}

/-- The condition at a point of the glued surface. -/
def P1kyGy (X : P1kwG) (N : P1kyNf) (U₁ U₂ : chain3.X.S → S2) (Ξ Ω' : Form E2 N.Y) : Prop :=
  ∀ y, ((p1MobAut (N.c y)).d (N.G U₂ y)).comp (Ω' y) =
    (X.G (p1Mob (N.c y) (N.G U₁ y)) (p1Mob (N.c y) (N.G U₂ y))).comp (Ξ y)

include L h H hB₁ hC₁ hB₂ hC₂ in
/-- **The condition on the surface is the condition on the three spheres.** -/
theorem p1ky_gy_iff : P1kyGy X N U₁ U₂ Ξ Ω' ↔ P1kyGm X T a U₁ U₂ (N.cp Ξ) (N.cp Ω') := by
  have mc := h.mp_c L H
  have m1 := h.mp_G L hB₁ hC₁
  have m2 := h.mp_G L hB₂ hC₂
  have kA := fun (z : S2) (hz : z ∈ p1bxWp a.1) => p1ky_gmY (X := X) (mc.A z hz) (m1.A z hz)
    (m2.A z hz) (Ω' (N.pA z)) (Ξ (N.pA z)) (N.dA z)
  have kB := fun (z : S2) (hz : z ∈ p1bxWm a.1) (hh : -1 / 2 ≤ p1nsHt z) => p1ky_gmY (X := X)
    (mc.B₁ z hz hh) (m1.B₁ z hz hh) (m2.B₁ z hz hh) (Ω' (N.pB z)) (Ξ (N.pB z)) (N.dB z)
  have kR := fun (z : S2) (hz : z ∈ p1bxWp a.2) (hh : -1 / 2 ≤ p1nsHt z) => p1ky_gmY (X := X)
    (mc.B₂ z hz hh) (m1.B₂ z hz hh) (m2.B₂ z hz hh) (Ω' (N.pB (gwIso_R z))) (Ξ (N.pB (gwIso_R z)))
      ((N.dB (gwIso_R z)).comp (p1kyDr z))
  have kC := fun (z : S2) (hz : z ∈ p1bxWm a.2) => p1ky_gmY (X := X) (mc.C z hz) (m1.C z hz)
    (m2.C z hz) (Ω' (N.pC z)) (Ξ (N.pC z)) (N.dC z)
  constructor
  · intro g
    refine ⟨fun z hz => ?_, fun w hw hh => ?_, fun z hz hh => ?_, fun w hw => ?_⟩
    · exact (kA z hz).1.symm.trans ((congrArg (fun K : E2 →L[ℝ] E2 => K.comp (N.dA z))
        (g (N.pA z))).trans (kA z hz).2)
    · exact (kB w hw hh).1.symm.trans ((congrArg (fun K : E2 →L[ℝ] E2 => K.comp (N.dB w))
        (g (N.pB w))).trans (kB w hw hh).2)
    · exact (kR z hz hh).1.symm.trans ((congrArg (fun K : E2 →L[ℝ] E2 =>
        K.comp ((N.dB (gwIso_R z)).comp (p1kyDr z))) (g (N.pB (gwIso_R z)))).trans (kR z hz hh).2)
    · exact (kC w hw).1.symm.trans ((congrArg (fun K : E2 →L[ℝ] E2 => K.comp (N.dC w))
        (g (N.pC w))).trans (kC w hw).2)
  · intro g
    obtain ⟨Ψ₁, e₁⟩ : ∃ Ψ₁ : Form E2 N.Y, ∀ y, Ψ₁ y =
        ((p1MobAut (N.c y)).d (N.G U₂ y)).comp (Ω' y) := ⟨_, fun _ => rfl⟩
    obtain ⟨Ψ₂, e₂⟩ : ∃ Ψ₂ : Form E2 N.Y, ∀ y, Ψ₂ y =
        (X.G (p1Mob (N.c y) (N.G U₁ y)) (p1Mob (N.c y) (N.G U₂ y))).comp (Ξ y) :=
      ⟨_, fun _ => rfl⟩
    have key : N.cp Ψ₁ = N.cp Ψ₂ := by
      refine p1ky_eq_of L (h.cpt L Ψ₁) (h.cpt L Ψ₂) ⟨fun z hz => ?_, fun w hw hh => ?_,
        fun z hz hh => ?_, fun w hw => ?_⟩
      · change (Ψ₁ (N.pA z)).comp (N.dA z) = (Ψ₂ (N.pA z)).comp (N.dA z)
        rw [e₁, e₂]
        exact (kA z hz).1.trans ((g.A z hz).trans (kA z hz).2.symm)
      · change (Ψ₁ (N.pB w)).comp (N.dB w) = (Ψ₂ (N.pB w)).comp (N.dB w)
        rw [e₁, e₂]
        exact (kB w hw hh).1.trans ((g.B₁ w hw hh).trans (kB w hw hh).2.symm)
      · change (Ψ₁ (N.pB (gwIso_R z))).comp ((N.dB (gwIso_R z)).comp (p1kyDr z)) =
          (Ψ₂ (N.pB (gwIso_R z))).comp ((N.dB (gwIso_R z)).comp (p1kyDr z))
        rw [e₁, e₂]
        exact (kR z hz hh).1.trans ((g.B₂ z hz hh).trans (kR z hz hh).2.symm)
      · change (Ψ₁ (N.pC w)).comp (N.dC w) = (Ψ₂ (N.pC w)).comp (N.dC w)
        rw [e₁, e₂]
        exact (kC w hw).1.trans ((g.C w hw).trans (kC w hw).2.symm)
    have k2 : Ψ₁ = Ψ₂ := by rw [← h.tc Ψ₁, key, h.tc Ψ₂]
    intro y
    rw [← e₁, ← e₂, k2]

end Gm

/-! ## 3. The memoir's bundle in terms of the relation on the three spheres -/

section Mem

variable {C : NTChart chain3 ntCentre3} {hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e}
  {h1 : ∀ j, C.A.s0 j = 1} {X : P1kwG} {T : P1hdTw chain3.X} {τ : Equiv.Perm (Fin 3)}
  {ψ₁ ψ₂ : OpenPartialHomeomorph S2 E2} {y₀ : (ntEuSc C) 0} {S₁ S₂ ε₁ ε₂ : ℝ}
  {f₁ f₁' f₂ f₂' : E2 × E2 × ℝ → E2 →L[ℝ] E2}
  (D₁ : P1kwSt (p1bucC1 C h1) (p1csA1_isStdNeck C) (p1ccD1 C) X (p1hhT1 T) ψ₁ (p1ccOA hσ 0 y₀) S₁
    ε₁ f₁ f₁')
  (D₂ : P1kwSt (p1bucC2 C h1) (p1csA2_isStdNeck C) (p1ccD2 C) X (p1hhT2 T) ψ₂ (p1ccPB h1 y₀) S₂
    ε₂ f₂ f₂')
  {a : ℂ × ℂ} {x₁ x₂ : (ntEuSc C) 0} {V : chain3.X.S → S2}
  (Y : P1kyHy C hσ h1 X T τ ψ₁ ψ₂ y₀ S₁ S₂ ε₁ ε₂ a x₁ x₂ V) {d : ℝ} {α : StableMap omS2 3 3 d}

local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

include D₁ D₂ Y in
/-- **A form of the memoir's bundle in terms of the three spheres.** -/
theorem P1kyRp.mem {w : (ntFib C) 0} {ζ : Form E2 α.dom}
    (h : P1kyRp C hσ h1 X T τ ψ₁ ψ₂ y₀ S₁ S₂ a V w α ζ) : ∃ F Q Ω : Form E2 chain3.X,
      P1kyFull F ∧ repC F w.1 ∧ P1kyCpt a Q ∧ P1kyGl a (p1kyU C x₁) (p1kyL C x₁ F) Q ∧
        P1kyRd T τ ψ₁ ψ₂ a (p1kyU C x₂) α ζ Ω ∧
          P1kyRl C hσ h1 X T ψ₁ ψ₂ y₀ S₁ S₂ a (p1kyU C x₁) (p1kyU C x₂) Q Ω := by
  obtain ⟨N, hN, F, ξ, Ξ, k1, k2, k3, k4, φ, k5, k6⟩ := h.ex
  have L := Y.lg
  have hc := Y.cen N hN
  have hv := Y.map N hN
  obtain ⟨Ω', hΩ⟩ : ∃ Ω' : Form E2 N.Y, ∀ y, Ω' y =
      (p1htDi N.c (N.G (p1kyU C x₂)) y).comp (φ.pullbackForm ζ y) := ⟨_, fun _ => rfl⟩
  have hd : ∀ y, ((p1MobAut (N.c y)).d (N.G (p1kyU C x₂) y)).comp (Ω' y) = φ.pullbackForm ζ y :=
    fun y => by rw [hΩ]; exact p1ka3_d_Di (c := N.c) (u := N.G (p1kyU C x₂)) (y := y) _
  have hg := hN.gl_own L (p1kyU_srcB x₁) (p1kyU_srcC x₁) (p1kyL C x₁ F)
  refine ⟨F, N.cp (N.own (p1kyU C x₁) (p1kyL C x₁ F)), N.cp Ω', k1, k2, hN.cpt L _, hg,
    ⟨hN.cpt L _, N, hN, φ, fun y => (k5 y).trans (hv y).symm, fun y => ?_⟩,
    (p1ky_key D₁ D₂ L Y.cx Y.g₁ Y.g₂ k1 k3 (hN.hc L k4) hg).rel ?_⟩
  · rw [hN.tc]; exact (hd y).symm
  · refine (p1ky_gy_iff L hN Y.tg (p1kyU_srcB x₁) (p1kyU_srcC x₁) (p1kyU_srcB x₂)
      (p1kyU_srcC x₂)).1 fun y => ?_
    rw [hd, hv, hc]; exact k6 y

include D₁ D₂ Y in
/-- **The hat gluing exists** for the form along the centre. -/
theorem p1ky_exists_hat' {N : P1kyNf} (hN : P1kyNa T τ ψ₁ ψ₂ a N) {F ξ : Form E2 chain3.X}
    (hξ : P1kyXi C hσ h1 T ψ₁ ψ₂ y₀ S₁ S₂ F ξ) : ∃ Ξ, N.hat (p1kyCen C T y₀) ξ Ξ := by
  obtain ⟨r₁, n₁⟩ := D₁.nb
  obtain ⟨r₂, n₂⟩ := D₂.nb
  refine hN.exists_hat Y.lg (n₁.congr' fun z hz => ⟨(p1ky_at1A hξ z).1.symm,
      (p1ky_at1B hξ (by linarith)).1.symm⟩)
    (n₂.congr' fun z hz => ⟨(p1ky_at2B hξ (by linarith) (u' := p1cgW2 (p1kyCen C T y₀))
        (ξ' := p1byPull1 ξ) ⟨rfl, rfl⟩).1.symm,
      (p1ky_at2C hξ z (u' := p1cgW2 (p1kyCen C T y₀)) (ξ' := p1byPull1 ξ) ⟨rfl, rfl⟩).1.symm⟩)
    Y.g₁.len Y.g₂.len (p1ky_xi_anti hξ)

include D₁ D₂ Y in
/-- **The converse.** -/
theorem p1ky_rp_of {w : (ntFib C) 0} {ζ : Form E2 α.dom} {F Q Ω : Form E2 chain3.X}
    (hanti : ∀ y, ζ y ∈ α.dom.antiLinearForms jStd (α.u y) y) (hF : P1kyFull F)
    (hr : repC F w.1) (hg : P1kyGl a (p1kyU C x₁) (p1kyL C x₁ F) Q)
    (hd : P1kyRd T τ ψ₁ ψ₂ a (p1kyU C x₂) α ζ Ω)
    (hR : P1kyRl C hσ h1 X T ψ₁ ψ₂ y₀ S₁ S₂ a (p1kyU C x₁) (p1kyU C x₂) Q Ω) :
    P1kyRp C hσ h1 X T τ ψ₁ ψ₂ y₀ S₁ S₂ a V w α ζ := by
  obtain ⟨cΩ, N, hN, φ, k1, k2⟩ := hd
  have L := Y.lg
  have hc := Y.cen N hN
  have hv := Y.map N hN
  obtain ⟨ξ, hξ⟩ := p1ky_exists_xi (C := C) (hσ := hσ) (h1 := h1) (T := T) (ψ₁ := ψ₁) (ψ₂ := ψ₂)
    (y₀ := y₀) D₁.two D₂.two hF
  obtain ⟨Ξ, hh⟩ := p1ky_exists_hat' D₁ D₂ Y hN hξ
  have t := p1ky_key D₁ D₂ L Y.cx Y.g₁ Y.g₂ hF hξ (hN.hc L hh) hg
  have g := P1kyRel.gm (by linarith [D₁.two]) (by linarith [D₂.two]) hR t
  rw [← hN.ct L cΩ] at g
  have gy := (p1ky_gy_iff L hN Y.tg (p1kyU_srcB x₁) (p1kyU_srcC x₁) (p1kyU_srcB x₂)
    (p1kyU_srcC x₂)).2 g
  refine ⟨hanti, N, hN, F, ξ, Ξ, hF, hr, hξ, hh, φ, fun y => (k1 y).trans (hv y), fun y => ?_⟩
  rw [k2, gy y, hv, hc]

end Mem

end GWMemoir
