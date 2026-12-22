import GWMemoir.P1NCa15

/-!
# Lifts near a map with one node and one marked point on the main sphere

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.15 (p. 73) and
Proposition 3.39, for the transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a nodal map with
one node, whose ghost sphere carries two marked points.

A family of maps `(V(s), u(s))` on two spheres, with gluing parameter `a(s)` and the position `c(s)`
of the coordinate of the node, is compared with a second family `(V′(s), u′(s))`, `a′(s)`, `c′(s)`.

* **`p1nc1_base_of_iso`**: the domain maps `e`, `f` at a point with `a = 0`, from an isomorphism;
* `P1ncDom.scale`, `P1ncDom.conj`, `P1ncDom.congr'`: properties of the domain maps;
* **`P1ncLift`**: the geometric form of a lift: the parameters `P(s) = (a′(s), …)`, the domain maps,
  the neck form, and the relations of the maps;
* **`P1ncLift.iso`**: a lift gives isomorphisms of the objects in normal form.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold
open GWMemoir.Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. The base point -/

lemma p1ncPair_inl (V u : S2 → S2) (c : ℂ) (y : S2) :
    P1ncPair V u c (Sum.inl y) = V (p1nc1Sc c y) := rfl

lemma p1ncPair_inr (V u : S2 → S2) (c : ℂ) (y : S2) : P1ncPair V u c (Sum.inr y) = u y := rfl

/-- The two maps are determined by the map on the two spheres. -/
lemma p1ncPair_inj {V u V' u' : S2 → S2} {c : ℂ} (h : P1ncPair V u c = P1ncPair V' u' c) :
    V = V' ∧ u = u' := by
  refine ⟨funext fun y => ?_, funext fun y => congrFun h (Sum.inr y)⟩
  obtain ⟨y', rfl⟩ := p1nc1Sc_surj c y
  exact congrFun h (Sum.inl y')

/-- For `c = 1` the map on two spheres is given by its two restrictions. -/
lemma p1ncPair_one (F : twoSpheres.S → S2) :
    P1ncPair (fun y => F (Sum.inl y)) (fun y => F (Sum.inr y)) 1 = F := by
  funext t
  rcases t with y | y
  · rw [p1ncPair_inl, p1nc1Sc_one]
  · rfl

/-- **`S_c ∘ e ∘ S_{c′}⁻¹` is a Möbius map.** -/
theorem p1nc1_exists_conj {c c' : ℂ} (hc : c ≠ 0) (hc' : c' ≠ 0) (e : p1Conf3) :
    ∃ e' : p1Conf3, ∀ y, p1Mob e' (p1nc1Sc c' y) = p1nc1Sc c (p1Mob e y) := by
  have hS : ∀ {b : ℂ}, b ≠ 0 → ∃ g : p1Conf3, ∀ y, p1Mob g y = p1nc1Sc b y := fun {b} hb => by
    refine ⟨p1ng1GhT b 0 0, fun y => ?_⟩
    refine p1mx_eq_of_chi (p1mx_continuous_mob _) (p1nc1Sc_continuous b)
      (p1mx_finite_lin 0 one_ne_zero) (fun w hw => ?_) y
    rw [p1ng1_mob_ghT hb (by simp) hw, p1nc1Sc_chi hb]
    congr 1; ring
  obtain ⟨g, hg⟩ := hS hc
  obtain ⟨g', hg'⟩ := hS hc'
  refine ⟨p1nf4TrOf (p1MAutComp (p1MobAut g').symm (p1MAutComp (p1MobAut e) (p1MobAut g))),
    fun y => ?_⟩
  rw [p1nf4_mob_trOf, ← hg' y]
  change p1Mob g (p1Mob e (p1MobInv g' (p1Mob g' y))) = _
  rw [p1MobInv_p1Mob, hg]

/-- **The domain maps at a point with `a = 0`** from an isomorphism. -/
theorem p1nc1_base_of_iso {β : ℝ → ℝ} {κ κ' : p1Conf3} {a a' c c' : ℂ} {V u V' u' : S2 → S2}
    {l l' : Fin 3 → Fin 3} {d : ℝ} {α α' : StableMap omS2 3 3 d} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hl' : Surjective l') (H : P1ncNF β κ a (P1ncPair V u c) l α)
    (H' : P1ncNF β κ' a' (P1ncPair V' u' c') l' α') (ha : a = 0) (hiso : Nonempty (α.Iso α')) :
    a' = 0 ∧ ∃ e f : p1Conf3, p1Mob e (pt 2) = pt 2 ∧ p1Mob f (pt 2) = pt 2 ∧
      p1Mob e (nodeU_chart.symm c') = nodeU_chart.symm c ∧ P1ncLab f l l' ∧
      (∀ y, V' y = p1ng1Tg κ κ' (V (p1Mob e y))) ∧
      ∀ y, u' y = p1ng1Tg κ κ' (u (p1Mob f y)) := by
  obtain ⟨g⟩ := hiso
  obtain ⟨ha', eB, f, h1, h2, h3, h4, h5, h6⟩ := p1nc1_rel_of_iso hl' H H' ha g
  obtain ⟨e, he⟩ := p1nc1_exists_conj hc hc' eB
  refine ⟨ha', e, f, ?_, h2, ?_, h4, fun y => ?_, h6⟩
  · have := he (pt 2)
    rwa [p1nc1Sc_pt2, h1, p1nc1Sc_pt2] at this
  · have := he (pt 0)
    rwa [p1nc1Sc_pt0 hc', h3, p1nc1Sc_pt0 hc] at this
  · obtain ⟨y', rfl⟩ := p1nc1Sc_surj c' y
    have := h5 y'
    rw [p1ncPair_inl, p1ncPair_inl] at this
    rw [this, he]

/-! ## 2. The domain maps -/

section Dom

variable {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {a c : S 0 → ℂ} {w : S 0 → ℂ × ℂ}
  {e f : p1Conf3} {c₀' : ℂ} {P : S 0 → ℂ × P1tcW} {c' : S 0 → ℂ}

/-- `D_A ∘ S_{c′} = S_c ∘ D_B`. -/
lemma P1ncDom.scale (H : P1ncDom U s₀ a c w e f c₀' P c') {s : S 0} (hs : s ∈ U) (y : S2) :
    p1Mob (p1ncDA (P s) (c s) (c' s)) (p1nc1Sc (c' s) y) = p1nc1Sc (c s) (p1tcD (P s) y) :=
  p1ncDA_scale (H.P_la s hs) (H.c_ne s hs) (H.c'_ne s hs) y

/-- The domain maps with an equal function `c′`. -/
lemma P1ncDom.congr' (H : P1ncDom U s₀ a c w e f c₀' P c') {c₁ : S 0 → ℂ}
    (hc₁ : IsScSmooth (F := ScBanach.const ℂ) U c₁) (h : ∀ s ∈ U, c' s = c₁ s) :
    P1ncDom U s₀ a c w e f c₀' P c₁ where
  isOpen := H.isOpen
  mem := H.mem
  P_smooth := H.P_smooth
  c_smooth := H.c_smooth
  c'_smooth := hc₁
  c_ne := H.c_ne
  c'_ne s hs := h s hs ▸ H.c'_ne s hs
  P_zero := H.P_zero
  P_la := H.P_la
  P_B := H.P_B
  zero := H.zero
  c'_base := (h s₀ H.mem).symm.trans H.c'_base
  DA_base y := h s₀ H.mem ▸ H.DA_base y
  DC_base := H.DC_base
  A0 s hs := h s hs ▸ H.A0 s hs
  A1 s hs := h s hs ▸ H.A1 s hs
  B0 := H.B0
  C0 := H.C0
  C1 := H.C1

end Dom

/-! ## 3. The lifts -/

/-- The parameters of a lift, with `c′` and `c`. -/
def p1ncPk {X : Type} (P : X → ℂ × P1tcW) (c c' : X → ℂ) (s : X) : ℂ × P1ncW :=
  ((P s).1, ((P s).2, (c' s, c s)))

/-- **A lift near `s₀` in geometric form.**  The parameters `P(s) = (a′(s), (κ₁, κ₂, d₊, d₋)(s))`
and the positions `c(s)`, `c′(s)` give the domain maps `D_A = p1ncDA`, `D_B = p1tcD`, `D_C = p1tcC`
(`dom`); on the neck they have the form of Theorem 2.57 (`neck`); the gluing parameters are related
by `par`; `rel` are the relations of the maps on the two spheres for `a = 0` and of the glued maps
for `a ≠ 0`. -/
structure P1ncLift (κ κ' : p1Conf3) {S : ScBanach} (U : Set (S 0)) (s₀ : S 0) (a c : S 0 → ℂ)
    (V u : S 0 → S2 → S2) (e f : p1Conf3) (c₀' : ℂ) (P : S 0 → ℂ × P1tcW) (c' : S 0 → ℂ)
    (V' u' : S 0 → S2 → S2) : Prop where
  dom : ∃ w, P1ncDom U s₀ a c w e f c₀' P c'
  neck : P1tc1NeckForm (fun q => p1tcB (p1ncJ q))
    (fun q => p1tcK1 (p1ncJ q)) (fun q => p1tcK2 (p1ncJ q)) (fun q => p1tcDp (p1ncJ q))
    (fun q => p1tcDm (p1ncJ q)) (‖(P s₀).2‖ + 1)
    (Metric.ball (P s₀).2 1 ×ˢ Metric.ball (c' s₀, c s₀) 1) (p1ncPk P c c') U
  par : ∀ s ∈ U, sdnl_cZ (a s) =
    Complex.exp (2 * Real.pi * (p1tcDm (P s) - p1tcDp (P s))) * sdnl_cZ (P s).1
  rel : ∀ s ∈ U, P1ncRel stdCutoff (p1ng1Tg κ κ') (p1Mob (p1ncDA (P s) (c s) (c' s)))
    (p1tcD (P s)) (p1tcC (P s)) (a s) (P s).1 (c s) (c' s) (V s) (u s) (V' s) (u' s)

section LiftSec

variable {κ κ' : p1Conf3} {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {a c : S 0 → ℂ}
  {V u : S 0 → S2 → S2} {e f : p1Conf3} {c₀' : ℂ} {P : S 0 → ℂ × P1tcW} {c' : S 0 → ℂ}
  {V' u' : S 0 → S2 → S2}

lemma P1ncLift.mono (H : P1ncLift κ κ' U s₀ a c V u e f c₀' P c' V' u') {U' : Set (S 0)}
    (hU' : IsOpen U') (hs : s₀ ∈ U') (hsub : U' ⊆ U) :
    P1ncLift κ κ' U' s₀ a c V u e f c₀' P c' V' u' where
  dom := H.dom.imp fun _ h => h.mono hU' hs hsub
  neck := by
    obtain ⟨ε, h₁, Hy, hd⟩ := H.neck
    exact ⟨ε, h₁, Hy, fun s h => hd s (hsub h)⟩
  par s h := H.par s (hsub h)
  rel s h := H.rel s (hsub h)

/-- **`D_B(c(a′)/y) = c(a)/D_C(y)`** for `a ≠ 0`. -/
theorem P1ncLift.conj (H : P1ncLift κ κ' U s₀ a c V u e f c₀' P c' V' u') {s : S 0} (hs : s ∈ U)
    (ha : a s ≠ 0) (y : S2) :
    p1tcD (P s) (p1ng1Inv (nodeSa_c (P s).1) y) = p1ng1Inv (nodeSa_c (a s)) (p1tcC (P s) y) := by
  obtain ⟨w, hd⟩ := H.dom
  have ha' : (P s).1 ≠ 0 := fun h => ha ((hd.zero s hs).2 h)
  exact p1tt_conj (hd.P_la s hs) ha' ha (H.par s hs) y

/-- **A lift gives isomorphisms** of the objects in normal form. -/
theorem P1ncLift.iso (H : P1ncLift κ κ' U s₀ a c V u e f c₀' P c' V' u') {s : S 0} (hs : s ∈ U)
    {l l' : Fin 3 → Fin 3} (hl : P1ncLab f l l') {d : ℝ} {α α' : StableMap omS2 3 3 d}
    (Hα : P1ncNF stdCutoff κ (a s) (P1ncPair (V s) (u s) (c s)) l α)
    (Hα' : P1ncNF stdCutoff κ' (P s).1 (P1ncPair (V' s) (u' s) (c' s)) l' α') :
    Nonempty (α.Iso α') := by
  obtain ⟨w, hd⟩ := H.dom
  refine p1nc1_iso_of_rel (DB := p1ttCf p1tcK1 p1tcK2 p1tcDp (P s))
    (DC := p1ttCg p1tcK1 p1tcK2 p1tcDm (P s)) Hα Hα' (hd.zero s hs) hl (hd.B0 s hs) (hd.C0 s hs)
    (hd.C1 s hs) (fun h => ?_) fun h => ⟨(H.rel s hs).ne h, H.conj hs h⟩
  have hP := (hd.zero s hs).1 h
  obtain ⟨r1, r2⟩ := (H.rel s hs).zero h
  refine ⟨p1tt_cf_zero_at hP, ?_, fun y => ?_, r2⟩
  · change p1tcC (P s) (pt 2) = _
    rw [p1tcC, p1tc1_cg_eq]
    exact p1tt_cf_zero_at hP
  · rw [p1ncPair_inl, p1ncPair_inl, r1, hd.scale hs]

end LiftSec

end GWMemoir
