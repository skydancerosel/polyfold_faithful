import GWMemoir.P1Hh3
import GWMemoir.P1CornerEv

/-!
# The charts at a twisted centre on the chain of three spheres: the objects

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and
Proposition 3.12.  The data and the radius conditions of the chart at the twisted centre
`V(y) = M_{A(y)}(u₀(y))` on the chain `A – B – C`, and its stable maps.

* `P1hhDat`: the twist `A`, the labelling of the marked points, the radius `r` of the sections, the
  bound `s` of both gluing parameters, and the length `s₁` of the part of the necks on which `A`
  may vary.
* `P1hhRad C D κ e ε`: the conditions, all of them equalities or inequalities for the centre and
  for the untwisted maps:
  - the untwisted maps are objects for `‖x‖ < r` (`rad`);
  - the areas of the centre are `∫ ω`, `0`, `0` (`cls`);
  - the sections vanish at the slice points `e₀`, `e₁` of the main sphere (`slice`), `dV` is
    injective there (`inj`), and `V(e₀)`, `V(e₁)`, `V(e₂)` are distinct (`val`);
  - `A` is constant for `|χ| ≤ e^{-2π(s₁ + 1)}` at the points of each node (`flat`), and
    `s₁ + 1 ≤ R(a)/2` for `0 < |a| < s` (`thin`);
  - `M_{A(y)}` moves points at distance `< e` to points at distance `< κ ≤ 1` (`mod`), and the
    untwisted maps are `e`-close to their models (`clo0`, `clo10`, `clo01`, `clo11`);
  - on the discs `d(z, e_i) ≤ ε`, `i = 0, 1`, of the main sphere the maps take the value `V(e_i)`
    only at `e_i` (`sig0`, `sig1`, `far0`, `far1`);
  - a Möbius map `m` between the glued main spheres of two parameters of the same type which fits
    with the node, and moves `e₀` or `e₁` by more than `ε`, changes the glued centre by at least
    `2κ` somewhere (`sep`).  The main sphere has no marked point.
* `P1hhOK C D`: such `κ`, `e`, `ε` exist.
* `p1hhO C hβ D`: the set `O`, the one of the untwisted chart with the bound `|a₁|, |a₂| < s`.
* **`p1hhObj5`**, **`p1hhObj`**: the stable map of a point of `O`, with the two slice points, and
  without; `p1hhObj_dom_u_00`, … : domain and map for each type; `p1hhObj_dom_eq`: the domain is
  the one of the untwisted chart.
* **`p1hhObj_genus`**, **`p1hhObj_class`**: genus `0` and class `[ℙ¹]`.
* **`p1hhObj_ev`**: the evaluation at the marked points, which does not depend on `a`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "𝕊" => p1jcSph jStd

/-! ## 1. The data and the conditions -/

/-- **The data of a chart at a twisted centre** on the chain of three spheres. -/
structure P1hhDat where
  /-- The twist. -/
  A : P1hdTw chain3.X
  /-- The labelling of the three marked points. -/
  lab : Equiv.Perm (Fin 3)
  /-- The radius of the sections. -/
  r : ℝ
  pos : 0 < r
  /-- The bound of the two gluing parameters. -/
  s : ℝ
  spos : 0 < s
  /-- The length of the part of the necks on which the twist may vary. -/
  s₁ : ℝ

section Model

variable (A : P1hdTw chain3.X) (a₁ a₂ : ℂ)

open Classical in
/-- The family on the sphere which contains the main sphere, in the coordinate of the main
sphere. -/
def p1hhCx (x : S2) : p1Conf3 :=
  if a₁ = 0 then p1hhCmp A 0 x
  else if a₂ = 0 then p1hfC (p1hhT1 A) a₁ x
  else p1hhC11 A a₁ a₂ ((p1c8ScAut a₁).ψ x)

/-- The model `x ↦ M_{C(x)}(x)` of the maps on the sphere which contains the main sphere. -/
def p1hhX (x : S2) : S2 := p1Mob (p1hhCx A a₁ a₂ x) x

open Classical in
/-- The position of the node, or of the marked point of the middle sphere, on that sphere. -/
def p1hhNd (a₁ : ℂ) : S2 := if a₁ = 0 then pt 2 else nodeU_chart.symm (nodeSa_c a₁)

lemma p1hhCx_zero (x : S2) : p1hhCx A 0 a₂ x = p1hhCmp A 0 x := if_pos rfl

lemma p1hhCx_10 {a₁ : ℂ} (h : a₁ ≠ 0) (x : S2) :
    p1hhCx A a₁ 0 x = p1hfC (p1hhT1 A) a₁ x := by
  rw [p1hhCx, if_neg h, if_pos rfl]

lemma p1hhCx_11 {a₁ a₂ : ℂ} (h : a₁ ≠ 0) (h' : a₂ ≠ 0) (x : S2) :
    p1hhCx A a₁ a₂ x = p1hhC11 A a₁ a₂ ((p1c8ScAut a₁).ψ x) := by
  rw [p1hhCx, if_neg h, if_neg h']

lemma p1hhNd_zero : p1hhNd 0 = pt 2 := if_pos rfl

lemma p1hhNd_ne {a₁ : ℂ} (h : a₁ ≠ 0) : p1hhNd a₁ = nodeU_chart.symm (nodeSa_c a₁) := if_neg h

/-- The values of the families on the glued surfaces are values of `A`. -/
lemma p1hhC10_mem (x : twoSpheres.S) : ∃ p, p1hhC10 A a₁ x = A.c p := by
  rcases x with y | y
  · change ∃ p, p1hfC (p1hhT1 A) a₁ (p1cgSc a₁ y) = _
    unfold p1hfC
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

lemma p1hhC01_mem (x : twoSpheres.S) : ∃ p, p1hhC01 A a₂ x = A.c p := by
  rcases x with y | y
  · exact ⟨_, rfl⟩
  · change ∃ p, p1hfC (p1hhT2 A) a₂ (gwIso_R y) = _
    unfold p1hfC
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

lemma p1hhC11_mem (y : S2) : ∃ p, p1hhC11 A a₁ a₂ y = A.c p := by
  unfold p1hhC11
  split_ifs
  · exact p1hhC10_mem A a₁ (Sum.inl y)
  · exact ⟨_, rfl⟩

lemma p1hhCx_mem (x : S2) : ∃ p, p1hhCx A a₁ a₂ x = A.c p := by
  unfold p1hhCx
  split_ifs
  · exact ⟨_, rfl⟩
  · unfold p1hfC
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  · exact p1hhC11_mem A a₁ a₂ _

end Model

variable (C : NTChart chain3 ntCentre3)

/-- The untwisted map `exp_{u₀}(η_x)` on the chain. -/
def p1hhU (x : (ntEuSc C) 0) : chain3.X.S → S2 := ntExp ntCentre3 C.L (ntocEta C x)

/-- **The radius conditions** of a chart at a twisted centre on the chain, with the constants `κ`,
`e`, `ε`. -/
structure P1hhRad (D : P1hhDat) (κ e ε : ℝ) : Prop where
  rad : P1coRad C p1Std D.r
  cls : P1hhCls D.A
  slice : ∀ {x : (ntEuSc C) 0}, ‖x‖ < D.r → ∀ i : Fin 3, i ≠ 2 →
    p1hhU C x (NTSph.comp chain3.k 0 (pt i)) = pt i
  inj : ∀ i : Fin 3, i ≠ 2 → Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
    (fun z : S2 => p1hhV D.A (NTSph.comp chain3.k 0 z)) (pt i))
  val : Injective fun i : Fin 3 => p1hhV D.A (NTSph.comp chain3.k 0 (pt i))
  len : 0 ≤ D.s₁
  flat : P1hhFlat D.A (p1hfRho D.s₁)
  thin : ∀ a : ℂ, a ≠ 0 → ‖a‖ < D.s → D.s₁ + 1 ≤ glLength a / 2
  κpos : 0 < κ
  κle : κ ≤ 1
  mod : ∀ (p : chain3.X.S) (w w' : S2), dist w w' < e →
    dist (p1Mob (D.A.c p) w) (p1Mob (D.A.c p) w') < κ
  clo0 : ∀ x : (ntEuSc C) 0, ‖x‖ < D.r → ∀ p, dist (p1hhU C x p) (ntCentre3.fold p) < e / 2
  clo10 : ∀ {β : ℝ → ℝ}, IsCutoff β → ∀ a₁ : ℂ, a₁ ≠ 0 → ‖a₁‖ < D.s →
    ∀ x : (ntEuSc C) 0, ‖x‖ < D.r → ∀ z : S2,
      dist (p1NGl β a₁ (p1cgW1 (p1hhU C x)) z) z < e / 2
  clo01 : ∀ {β : ℝ → ℝ}, IsCutoff β → ∀ a₂ : ℂ, a₂ ≠ 0 → ‖a₂‖ < D.s →
    ∀ x : (ntEuSc C) 0, ‖x‖ < D.r → ∀ z : S2,
      dist (p1NGl β a₂ (p1cgW2 (p1hhU C x)) z) (pt 2) < e / 2
  clo11 : ∀ {β : ℝ → ℝ}, IsCutoff β → ∀ a₁ a₂ : ℂ, a₁ ≠ 0 → ‖a₁‖ < D.s → a₂ ≠ 0 → ‖a₂‖ < D.s →
    ∀ x : (ntEuSc C) 0, ‖x‖ < D.r → ∀ y : S2,
      dist (p1cgGl11 (p1hhU C x) β a₁ a₂ y) (p1cgSc a₁ y) < e / 2
  far0 : ∀ z : S2, dist z (pt 0) ≤ ε → P1hfFar (p1hfRho D.s₁) z
  far1 : ∀ z : S2, dist z (pt 1) ≤ ε → P1hfFar (p1hfRho D.s₁) z
  sig0 : ∀ x : (ntEuSc C) 0, ‖x‖ < D.r → ∀ z : S2, dist z (pt 0) ≤ ε →
    D.A.act (p1hhU C x) (NTSph.comp chain3.k 0 z) = p1hhV D.A (NTSph.comp chain3.k 0 (pt 0)) →
      z = pt 0
  sig1 : ∀ x : (ntEuSc C) 0, ‖x‖ < D.r → ∀ z : S2, dist z (pt 1) ≤ ε →
    D.A.act (p1hhU C x) (NTSph.comp chain3.k 0 z) = p1hhV D.A (NTSph.comp chain3.k 0 (pt 1)) →
      z = pt 1
  sep : ∀ a₁ a₂ a₁' a₂' : ℂ, ‖a₁‖ < D.s → ‖a₂‖ < D.s → ‖a₁'‖ < D.s → ‖a₂'‖ < D.s →
    (a₁ = 0 ↔ a₁' = 0) → (a₂ = 0 ↔ a₂' = 0) → ∀ m : HolAutS2, m.φ (p1hhNd a₁) = p1hhNd a₁' →
      (ε < dist (m.φ (pt 0)) (pt 0) ∨ ε < dist (m.φ (pt 1)) (pt 1)) →
        ∃ z, 2 * κ ≤ dist (p1hhX D.A a₁' a₂' (m.φ z)) (p1hhX D.A a₁ a₂ z)

/-- **The radius conditions of a chart at a twisted centre on the chain.** -/
def P1hhOK (D : P1hhDat) : Prop := ∃ κ e ε, P1hhRad C D κ e ε

/-! ## 2. The set `O` -/

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The set `O`** of the chart: the one of the untwisted chart with the bound
`|a₁|, |a₂| < s`. -/
def p1hhO (D : P1hhDat) : Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0) :=
  p1cuO C hβ D.r ∩ {q | ‖q.1‖ < D.s}

variable {C hβ} {D : P1hhDat}

/-- A point of `O` as a point of the set `O` of the untwisted chart. -/
def p1hhOld (q : p1hhO C hβ D) : p1cuO C hβ D.r := ⟨q.1, q.2.1⟩

@[simp] lemma p1hhOld_val (q : p1hhO C hβ D) : (p1hhOld q).1 = q.1 := rfl

lemma p1hh_half₁ (q : p1hhO C hβ D) : ‖q.1.1.1‖ < 1 / 2 := (p1cu_mem_coO (p1hhOld q)).1

lemma p1hh_half₂ (q : p1hhO C hβ D) : ‖q.1.1.2‖ < 1 / 2 := (p1cu_mem_coO (p1hhOld q)).2.1

lemma p1hh_norm_lt (q : p1hhO C hβ D) : ‖q.1.2‖ < D.r := (p1cu_mem_coO (p1hhOld q)).2.2

lemma p1hh_lt₁ (q : p1hhO C hβ D) : ‖q.1.1.1‖ < D.s := (norm_fst_le q.1.1).trans_lt q.2.2

lemma p1hh_lt₂ (q : p1hhO C hβ D) : ‖q.1.1.2‖ < D.s := (norm_snd_le q.1.1).trans_lt q.2.2

/-! ## 3. The regularity and the area of the maps -/

section Maps

variable {κ e ε : ℝ} (h : P1hhRad C D κ e ε)

include h in
lemma P1hhRad.ok : P1hhOK C D := ⟨κ, e, ε, h⟩

include h in
/-- `A` is constant beyond the middle of the necks. -/
lemma P1hhRad.exp_le {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < D.s) :
    Real.exp (-Real.pi * glLength a) ≤ p1hfRho D.s₁ := p1hf_thin (h.thin a ha0 ha)

include h in
lemma P1hhRad.rho_le : p1hfRho D.s₁ ≤ 1 := by
  have := h.len
  exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])

include h in
lemma P1hhRad.norm_c_le {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < D.s) : ‖nodeSa_c a‖ ≤ 1 := by
  have h1 := p1hf_c_div_lt (h.exp_le ha0 ha)
  have h0 := h.flat.pos
  have h2 := h.rho_le
  rw [div_lt_iff₀ h0] at h1
  nlinarith

variable (C) in
lemma p1hhU_zero : p1hhU C 0 = ntCentre3.fold := by
  have h1 := p1CMapE00_zero C p1Std
  funext x
  have h2 := congrFun h1 x
  change p1Mob p1Std (p1hhU C 0 x) = p1Mob p1Std _ at h2
  rwa [p1Mob_std, p1Mob_std] at h2

include h in
lemma p1hh_obj_reg00 {x : (ntEuSc C) 0} (hx : ‖x‖ < D.r) :
    NTOCReg (T := chain3) (C.δ 0) (D.A.act (p1hhU C x)) := by
  have h1 := (h.rad.obj x hx).1
  rw [p1CMapE00, p1hh_map00_std] at h1
  exact p1hh_reg00 D.A C.h0 h1

include h in
lemma p1hh_obj_reg10 (hβ : IsCutoff β) {x : (ntEuSc C) 0} (hx : ‖x‖ < D.r) {a₁ : ℂ}
    (ha0 : a₁ ≠ 0) (ha : ‖a₁‖ < 1 / 2) (has : ‖a₁‖ < D.s) :
    P1NReg0 (C.δ 0) (p1hhMap10 D.A β a₁ (p1hhU C x)) := by
  have h1 := (h.rad.adm x hx).reg10 hβ p1Std ha0 ha
  rw [p1hh_map10_std] at h1
  exact p1hh_reg10 h.flat (h.exp_le ha0 has) C.h0 h1

include h in
lemma p1hh_obj_reg01 (hβ : IsCutoff β) {x : (ntEuSc C) 0} (hx : ‖x‖ < D.r) {a₂ : ℂ}
    (ha0 : a₂ ≠ 0) (ha : ‖a₂‖ < 1 / 2) (has : ‖a₂‖ < D.s) :
    P1NReg0 (C.δ 0) (p1hhMap01 D.A β a₂ (p1hhU C x)) := by
  have h1 := (h.rad.adm x hx).reg01 hβ p1Std ha0 ha
  rw [p1hh_map01_std] at h1
  exact p1hh_reg01 h.flat (h.exp_le ha0 has) C.h0 h1

include h in
lemma p1hh_obj_reg11 (hβ : IsCutoff β) {x : (ntEuSc C) 0} (hx : ‖x‖ < D.r) {a₁ a₂ : ℂ}
    (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (has₁ : ‖a₁‖ < D.s) (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2)
    (has₂ : ‖a₂‖ < D.s) : P1NRegSa a₁ ha0₁ ha₁ (p1hhMap11 D.A β a₁ a₂ (p1hhU C x)) := by
  have h1 := (h.rad.adm x hx).reg11 hβ p1Std ha0₁ ha₁ ha0₂ ha₂ ha0₁ ha₁
  rw [p1hh_map11_std] at h1
  exact p1hh_reg11 h.flat (h.exp_le ha0₁ has₁) (p1hf_norm_c_lt_one ha0₁ ha₁).le
    (h.exp_le ha0₂ has₂) h1

include h in
lemma P1hhRad.zero_lt : ‖(0 : (ntEuSc C) 0)‖ < D.r := by rw [norm_zero]; exact D.pos

include h in
lemma P1hhRad.clo0' {x : (ntEuSc C) 0} (hx : ‖x‖ < D.r) (p : chain3.X.S) :
    dist (p1hhU C x p) (ntCentre3.fold p) < e :=
  (h.clo0 x hx p).trans_le (by
    have := dist_nonneg.trans_lt (h.clo0 x hx p); linarith)

lemma p1hh_near {a b c : S2} {t : ℝ} (h1 : dist a c < t / 2) (h2 : dist b c < t / 2) :
    dist a b < t := (dist_triangle_right a b c).trans_lt (by linarith)

include h in
/-- **The areas over `a = 0`** are those of the centre. -/
theorem p1hh_obj_area00 {x : (ntEuSc C) 0} (hx : ‖x‖ < D.r) (y : S2) :
    chain3.X.area omS2 (D.A.act (p1hhU C x)) (NTSph.comp chain3.k 0 y) = p1soA ∧
      chain3.X.area omS2 (D.A.act (p1hhU C x)) (NTSph.comp chain3.k 1 y) = 0 ∧
      chain3.X.area omS2 (D.A.act (p1hhU C x)) (NTSph.comp chain3.k 2 y) = 0 := by
  have hr := p1hh_obj_reg00 h hx
  have hj : P1jcReg chain3.X 3 (C.δ 0) (D.A.act (p1hhU C x)) :=
    ⟨hr.continuous, fun p hp x hx => hr.nodal x ⟨p, hp, hx⟩,
      fun x hx => hr.regular x fun ⟨p, hp, hxp⟩ => hx p hp hxp⟩
  have he : ∀ p, dist (p1hhU C x p) (ntCentre3.fold p) < e := h.clo0' hx
  have key : ∀ v, chain3.X.area omS2 (D.A.act (p1hhU C x)) (NTSph.comp chain3.k v y) =
      chain3.X.area omS2 (p1hhV D.A) (NTSph.comp chain3.k v (pt 0)) := fun v =>
    (p1hh_area_near hj C.hδ0 (C.hδ 0).le _ (fun y => (p1hhV_smooth D.A y).of_le (by simp))
      fun p _ => (h.mod p _ _ (he p)).trans_le h.κle).trans
      (p1so_area_congr_comp (p1hh_comp_congr v y (pt 0)))
  exact ⟨(key 0).trans h.cls.main, (key 1).trans h.cls.mid, (key 2).trans h.cls.last⟩

include h in
/-- **The areas over `a₁ ≠ 0 = a₂`.** -/
theorem p1hh_obj_area10 (hβ : IsCutoff β) {x : (ntEuSc C) 0} (hx : ‖x‖ < D.r) {a₁ : ℂ}
    (ha0 : a₁ ≠ 0) (ha : ‖a₁‖ < 1 / 2) (has : ‖a₁‖ < D.s) (y : S2) :
    twoSpheres.area omS2 (p1hhMap10 D.A β a₁ (p1hhU C x)) (Sum.inl y) = p1soA ∧
      twoSpheres.area omS2 (p1hhMap10 D.A β a₁ (p1hhU C x)) (Sum.inr y) = 0 := by
  have hr := p1hh_obj_reg10 h hβ hx ha0 ha has
  have hr0 := p1hh_obj_reg10 h hβ h.zero_lt ha0 ha has
  rw [p1hhU_zero] at hr0
  have hd : ∀ z : twoSpheres.S, dist (p1hhMap10 D.A β a₁ (p1hhU C x) z)
      (p1hhMap10 D.A β a₁ ntCentre3.fold z) < 1 := fun z => by
    obtain ⟨p, hp⟩ := p1hhC10_mem D.A a₁ z
    change dist (p1Mob _ _) (p1Mob _ _) < 1
    rw [hp]
    refine (h.mod p _ _ ?_).trans_le h.κle
    rcases z with z | z
    · have h2 := h.clo10 hβ a₁ ha0 has 0 h.zero_lt (p1cgSc a₁ z)
      rw [p1hhU_zero] at h2
      exact p1hh_near (h.clo10 hβ a₁ ha0 has x hx (p1cgSc a₁ z)) h2
    · exact h.clo0' hx _
  have hC := p1hh_V10_C1 h.flat hβ (h.exp_le ha0 has) hr0
  obtain ⟨h1, h2⟩ := p1hh_area10 h.flat hβ h.cls (h.exp_le ha0 has) hr0 y
  exact ⟨(p1hh_area_near (p1hf_reg0_jcReg hr) C.hδ0 (C.hδ 0).le _ hC fun z _ => hd z).trans h1,
    (p1hh_area_near (p1hf_reg0_jcReg hr) C.hδ0 (C.hδ 0).le _ hC fun z _ => hd z).trans h2⟩

include h in
/-- **The areas over `a₁ = 0 ≠ a₂`.** -/
theorem p1hh_obj_area01 (hβ : IsCutoff β) {x : (ntEuSc C) 0} (hx : ‖x‖ < D.r) {a₂ : ℂ}
    (ha0 : a₂ ≠ 0) (ha : ‖a₂‖ < 1 / 2) (has : ‖a₂‖ < D.s) (y : S2) :
    twoSpheres.area omS2 (p1hhMap01 D.A β a₂ (p1hhU C x)) (Sum.inl y) = p1soA ∧
      twoSpheres.area omS2 (p1hhMap01 D.A β a₂ (p1hhU C x)) (Sum.inr y) = 0 := by
  have hr := p1hh_obj_reg01 h hβ hx ha0 ha has
  have hd : ∀ z : twoSpheres.S, dist (p1hhMap01 D.A β a₂ (p1hhU C x) z)
      (p1hhMap01 D.A β a₂ ntCentre3.fold z) < 1 := fun z => by
    obtain ⟨p, hp⟩ := p1hhC01_mem D.A a₂ z
    change dist (p1Mob _ _) (p1Mob _ _) < 1
    rw [hp]
    refine (h.mod p _ _ ?_).trans_le h.κle
    rcases z with z | z
    · exact h.clo0' hx _
    · have h2 := h.clo01 hβ a₂ ha0 has 0 h.zero_lt (gwIso_R z)
      rw [p1hhU_zero] at h2
      exact p1hh_near (h.clo01 hβ a₂ ha0 has x hx (gwIso_R z)) h2
  have hC := p1hh_V01_C1 h.flat hβ (h.exp_le ha0 has)
  obtain ⟨h1, h2⟩ := p1hh_area01 h.flat hβ h.cls (h.exp_le ha0 has) y
  exact ⟨(p1hh_area_near (p1hf_reg0_jcReg hr) C.hδ0 (C.hδ 0).le _ hC fun z _ => hd z).trans h1,
    (p1hh_area_near (p1hf_reg0_jcReg hr) C.hδ0 (C.hδ 0).le _ hC fun z _ => hd z).trans h2⟩

include h in
/-- **The area over `a₁, a₂ ≠ 0`.** -/
theorem p1hh_obj_area11 (hβ : IsCutoff β) {x : (ntEuSc C) 0} (hx : ‖x‖ < D.r) {a₁ a₂ : ℂ}
    (ha0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2) (has₁ : ‖a₁‖ < D.s) (ha0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2)
    (has₂ : ‖a₂‖ < D.s) (y : S2) :
    (nodeSa_surf a₁ ha0₁ ha₁).area omS2 (p1hhMap11 D.A β a₁ a₂ (p1hhU C x)) y = p1soA := by
  have hr := p1hh_obj_reg11 h hβ hx ha0₁ ha₁ has₁ ha0₂ ha₂ has₂
  have hr0 := p1hh_obj_reg10 h hβ h.zero_lt ha0₁ ha₁ has₁
  rw [p1hhU_zero] at hr0
  have hd : ∀ z : S2, dist (p1hhMap11 D.A β a₁ a₂ (p1hhU C x) z)
      (p1hhMap11 D.A β a₁ a₂ ntCentre3.fold z) < 1 := fun z => by
    obtain ⟨p, hp⟩ := p1hhC11_mem D.A a₁ a₂ z
    change dist (p1Mob _ _) (p1Mob _ _) < 1
    rw [hp]
    refine (h.mod p _ _ ?_).trans_le h.κle
    have h2 := h.clo11 hβ a₁ a₂ ha0₁ has₁ ha0₂ has₂ 0 h.zero_lt z
    rw [p1hhU_zero] at h2
    exact p1hh_near (h.clo11 hβ a₁ a₂ ha0₁ has₁ ha0₂ has₂ x hx z) h2
  have hj : P1jcReg 𝕊 3 1 (p1hhMap11 D.A β a₁ a₂ (p1hhU C x)) :=
    ⟨hr.continuous, fun p hp => absurd hp (Set.notMem_empty p), fun x _ => hr.regular x⟩
  have h1 := p1hh_area11 h.flat hβ h.cls h.rho_le ha0₁ ha₁ (h.exp_le ha0₁ has₁)
    (h.exp_le ha0₂ has₂) hr0 y
  exact (p1hh_area_near hj one_pos (by nlinarith [Real.pi_gt_three]) y
    (p1hh_V11_C1 h.flat hβ h.rho_le ha0₁ ha₁ (h.exp_le ha0₁ has₁) (h.exp_le ha0₂ has₂) hr0)
    fun z _ => hd z).trans h1

end Maps

/-! ## 4. The object map -/

section Obj

variable (h : P1hhOK C D) (q : p1hhO C hβ D)

include h

lemma p1hhOK_reg00 : NTOCReg (T := chain3) (C.δ 0) (D.A.act (p1hhU C q.1.2)) :=
  let ⟨_, _, _, hR⟩ := h
  p1hh_obj_reg00 hR (p1hh_norm_lt q)

lemma p1hhOK_area00 : P1coArea00 (D.A.act (p1hhU C q.1.2)) :=
  let ⟨_, _, _, hR⟩ := h
  have h1 := fun z => p1hh_obj_area00 hR (p1hh_norm_lt q) z
  ⟨fun z => (h1 z).1.symm ▸ p1soA_pos, fun z => (h1 z).2.1.ge, fun z => (h1 z).2.2.ge⟩

lemma p1hhOK_reg10 (h₁ : q.1.1.1 ≠ 0) :
    P1NReg0 (C.δ 0) (p1hhMap10 D.A β q.1.1.1 (p1hhU C q.1.2)) :=
  let ⟨_, _, _, hR⟩ := h
  p1hh_obj_reg10 hR hβ (p1hh_norm_lt q) h₁ (p1hh_half₁ q) (p1hh_lt₁ q)

lemma p1hhOK_area10 (h₁ : q.1.1.1 ≠ 0) :
    P1NArea0 (p1hhMap10 D.A β q.1.1.1 (p1hhU C q.1.2)) :=
  let ⟨_, _, _, hR⟩ := h
  have h1 := fun z => p1hh_obj_area10 hR hβ (p1hh_norm_lt q) h₁ (p1hh_half₁ q) (p1hh_lt₁ q) z
  ⟨fun z => (h1 z).1.symm ▸ p1soA_pos, fun z => (h1 z).2.ge⟩

lemma p1hhOK_reg01 (h₂ : q.1.1.2 ≠ 0) :
    P1NReg0 (C.δ 0) (p1hhMap01 D.A β q.1.1.2 (p1hhU C q.1.2)) :=
  let ⟨_, _, _, hR⟩ := h
  p1hh_obj_reg01 hR hβ (p1hh_norm_lt q) h₂ (p1hh_half₂ q) (p1hh_lt₂ q)

lemma p1hhOK_area01 (h₂ : q.1.1.2 ≠ 0) :
    P1NArea0 (p1hhMap01 D.A β q.1.1.2 (p1hhU C q.1.2)) :=
  let ⟨_, _, _, hR⟩ := h
  have h1 := fun z => p1hh_obj_area01 hR hβ (p1hh_norm_lt q) h₂ (p1hh_half₂ q) (p1hh_lt₂ q) z
  ⟨fun z => (h1 z).1.symm ▸ p1soA_pos, fun z => (h1 z).2.ge⟩

lemma p1hhOK_reg11 (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 ≠ 0) : P1NRegSa q.1.1.1 h₁ (p1hh_half₁ q)
    (p1hhMap11 D.A β q.1.1.1 q.1.1.2 (p1hhU C q.1.2)) :=
  let ⟨_, _, _, hR⟩ := h
  p1hh_obj_reg11 hR hβ (p1hh_norm_lt q) h₁ (p1hh_half₁ q) (p1hh_lt₁ q) h₂ (p1hh_half₂ q)
    (p1hh_lt₂ q)

lemma p1hhOK_area11 (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 ≠ 0) (y : S2) :
    (nodeSa_surf q.1.1.1 h₁ (p1hh_half₁ q)).area omS2
      (p1hhMap11 D.A β q.1.1.1 q.1.1.2 (p1hhU C q.1.2)) y = p1soA :=
  let ⟨_, _, _, hR⟩ := h
  p1hh_obj_area11 hR hβ (p1hh_norm_lt q) h₁ (p1hh_half₁ q) (p1hh_lt₁ q) h₂ (p1hh_half₂ q)
    (p1hh_lt₂ q) y

lemma p1hhOK_areaSa (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 ≠ 0) : P1NAreaSa q.1.1.1 h₁ (p1hh_half₁ q)
    (p1hhMap11 D.A β q.1.1.1 q.1.1.2 (p1hhU C q.1.2)) := fun y => by
  rw [p1hhOK_area11 h q h₁ h₂ y]; exact p1soA_pos.le

/-- **The object over `a₁ = a₂ = 0`**, with the two slice points. -/
def p1hhObj00 : StableMap omS2 5 3 (C.δ 0) :=
  p1CObj00 (C.δ 0) (D.A.act (p1hhU C q.1.2)) (p1hhOK_reg00 h q) (p1hhOK_area00 h q)

/-- **The object over `a₁ ≠ 0 = a₂`**, with the two slice points. -/
def p1hhObj10 (h₁ : q.1.1.1 ≠ 0) : StableMap omS2 5 3 (C.δ 0) :=
  p1NObjM (C.δ 0) (p1hhMap10 D.A β q.1.1.1 (p1hhU C q.1.2)) (p1cdZ10 (nodeSa_c q.1.1.1))
    (p1cdAdm10 (p1cdPar_c h₁ (p1hh_half₁ q))) (p1hhOK_reg10 h q h₁) (p1hhOK_area10 h q h₁)

/-- **The object over `a₁ = 0 ≠ a₂`**, with the two slice points. -/
def p1hhObj01 (h₂ : q.1.1.2 ≠ 0) : StableMap omS2 5 3 (C.δ 0) :=
  p1NObjM (C.δ 0) (p1hhMap01 D.A β q.1.1.2 (p1hhU C q.1.2)) (p1cdZ01 (nodeSa_c q.1.1.2))
    (p1cdAdm01 (p1cdPar_c h₂ (p1hh_half₂ q))) (p1hhOK_reg01 h q h₂) (p1hhOK_area01 h q h₂)

/-- **The object over `a₁, a₂ ≠ 0`**, with the two slice points. -/
def p1hhObj11 (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 ≠ 0) : StableMap omS2 5 3 (C.δ 0) :=
  p1NObjSphM h₁ (p1hh_half₁ q) (C.δ 0) (p1hhMap11 D.A β q.1.1.1 q.1.1.2 (p1hhU C q.1.2))
    (p1cdW (nodeSa_c q.1.1.1) (nodeSa_c q.1.1.2))
    (p1cdW_injective (p1cdPar_c h₁ (p1hh_half₁ q)) (p1cdPar_c h₂ (p1hh_half₂ q))) (by norm_num)
    (p1hhOK_reg11 h q h₁ h₂) (p1hhOK_areaSa h q h₁ h₂)

open Classical in
/-- **The object of the point `q = ((a₁, a₂), x)`** with the two slice points and the three marked
points. -/
def p1hhObj5 : StableMap omS2 5 3 (C.δ 0) :=
  if h₁ : q.1.1.1 = 0 then
    if h₂ : q.1.1.2 = 0 then p1hhObj00 h q else p1hhObj01 h q h₂
  else
    if h₂ : q.1.1.2 = 0 then p1hhObj10 h q h₁ else p1hhObj11 h q h₁ h₂

theorem p1hhObj5_of_00 (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 = 0) :
    p1hhObj5 h q = p1hhObj00 h q := by rw [p1hhObj5, dif_pos h₁, dif_pos h₂]

theorem p1hhObj5_of_01 (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 ≠ 0) :
    p1hhObj5 h q = p1hhObj01 h q h₂ := by rw [p1hhObj5, dif_pos h₁, dif_neg h₂]

theorem p1hhObj5_of_10 (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 = 0) :
    p1hhObj5 h q = p1hhObj10 h q h₁ := by rw [p1hhObj5, dif_neg h₁, dif_pos h₂]

theorem p1hhObj5_of_11 (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 ≠ 0) :
    p1hhObj5 h q = p1hhObj11 h q h₁ h₂ := by rw [p1hhObj5, dif_neg h₁, dif_neg h₂]

/-- **The components which are unstable without the slice points carry positive area.** -/
theorem p1hhObj5_forget (τ : Equiv.Perm (Fin 3)) :
    ∀ y, ((p1hhObj5 h q).dom.forgetMarked (p1cdLab τ)).IsUnstableComponent y →
      0 < (p1hhObj5 h q).dom.area omS2 (p1hhObj5 h q).u y := by
  by_cases h₁ : q.1.1.1 = 0
  · by_cases h₂ : q.1.1.2 = 0
    · rw [p1hhObj5_of_00 h q h₁ h₂]
      exact p1CObj00_forget τ _ _ _ _
    · rw [p1hhObj5_of_01 h q h₁ h₂]
      intro x hx
      change S22 at x
      rcases x with y | y
      · exact (p1hhOK_area01 h q h₂).main y
      · exact absurd hx (p1co01F_ghost τ (p1cdPar_c h₂ (p1hh_half₂ q)) y)
  · by_cases h₂ : q.1.1.2 = 0
    · rw [p1hhObj5_of_10 h q h₁ h₂]
      intro x hx
      change S22 at x
      rcases x with y | y
      · exact (p1hhOK_area10 h q h₁).main y
      · exact absurd hx (p1co10F_ghost τ (p1cdPar_c h₁ (p1hh_half₁ q)) y)
    · rw [p1hhObj5_of_11 h q h₁ h₂]
      intro x hx
      exact absurd hx (p1co11F_stable τ (p1cdPar_c h₁ (p1hh_half₁ q))
        (p1cdPar_c h₂ (p1hh_half₂ q)) x)

/-- **The object of the point `q = ((a₁, a₂), x)` of `O`**, of class `(3, δ₀)` with three marked
points. -/
def p1hhObj : StableMap omS2 3 3 (C.δ 0) :=
  (p1hhObj5 h q).forgetMarked (p1cdLab D.lab) (p1hhObj5_forget h q D.lab)

/-- The domain and the map of the object over `a₁ = a₂ = 0`. -/
theorem p1hhObj_dom_u_00 (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 = 0) :
    (p1hhObj h q).dom = chain3Dom D.lab ∧ HEq (p1hhObj h q).u (D.A.act (p1hhU C q.1.2)) := by
  change (p1hhObj5 h q).dom.forgetMarked (p1cdLab D.lab) = _ ∧ HEq (p1hhObj5 h q).u _
  rw [p1hhObj5_of_00 h q h₁ h₂]
  exact ⟨rfl, HEq.rfl⟩

/-- The domain and the map of the object over `a₁ = 0 ≠ a₂`. -/
theorem p1hhObj_dom_u_01 (h₁ : q.1.1.1 = 0) (h₂ : q.1.1.2 ≠ 0) :
    (p1hhObj h q).dom = p1CDom01F D.lab q.1.1.2 h₂ (p1hh_half₂ q) ∧
      HEq (p1hhObj h q).u (p1hhMap01 D.A β q.1.1.2 (p1hhU C q.1.2)) := by
  change (p1hhObj5 h q).dom.forgetMarked (p1cdLab D.lab) = _ ∧ HEq (p1hhObj5 h q).u _
  rw [p1hhObj5_of_01 h q h₁ h₂]
  exact ⟨rfl, HEq.rfl⟩

/-- The domain and the map of the object over `a₁ ≠ 0 = a₂`. -/
theorem p1hhObj_dom_u_10 (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 = 0) :
    (p1hhObj h q).dom = p1CDom10F D.lab q.1.1.1 h₁ (p1hh_half₁ q) ∧
      HEq (p1hhObj h q).u (p1hhMap10 D.A β q.1.1.1 (p1hhU C q.1.2)) := by
  change (p1hhObj5 h q).dom.forgetMarked (p1cdLab D.lab) = _ ∧ HEq (p1hhObj5 h q).u _
  rw [p1hhObj5_of_10 h q h₁ h₂]
  exact ⟨rfl, HEq.rfl⟩

/-- The domain and the map of the object over `a₁, a₂ ≠ 0`. -/
theorem p1hhObj_dom_u_11 (h₁ : q.1.1.1 ≠ 0) (h₂ : q.1.1.2 ≠ 0) :
    (p1hhObj h q).dom =
        p1CDom11F D.lab q.1.1.1 q.1.1.2 h₁ (p1hh_half₁ q) h₂ (p1hh_half₂ q) ∧
      HEq (p1hhObj h q).u (p1hhMap11 D.A β q.1.1.1 q.1.1.2 (p1hhU C q.1.2)) := by
  change (p1hhObj5 h q).dom.forgetMarked (p1cdLab D.lab) = _ ∧ HEq (p1hhObj5 h q).u _
  rw [p1hhObj5_of_11 h q h₁ h₂]
  exact ⟨rfl, HEq.rfl⟩

/-- **The domain is the one of the untwisted chart**: it does not depend on the twist. -/
theorem p1hhObj_dom_eq (h' : P1coRad C p1Std D.r) :
    (p1hhObj h q).dom = (p1CObjF h' hβ (p1cuPt (p1hhOld q)) D.lab).dom := by
  by_cases h₁ : q.1.1.1 = 0
  · by_cases h₂ : q.1.1.2 = 0
    · exact (p1hhObj_dom_u_00 h q h₁ h₂).1.trans
        (p1CObjF_dom_00 h' hβ (p1cuPt (p1hhOld q)) D.lab h₁ h₂).symm
    · exact (p1hhObj_dom_u_01 h q h₁ h₂).1.trans
        (p1CObjF_dom_01 h' hβ (p1cuPt (p1hhOld q)) D.lab h₁ h₂).symm
  · by_cases h₂ : q.1.1.2 = 0
    · exact (p1hhObj_dom_u_10 h q h₁ h₂).1.trans
        (p1CObjF_dom_10 h' hβ (p1cuPt (p1hhOld q)) D.lab h₁ h₂).symm
    · exact (p1hhObj_dom_u_11 h q h₁ h₂).1.trans
        (p1CObjF_dom_11 h' hβ (p1cuPt (p1hhOld q)) D.lab h₁ h₂).symm

/-! ## 5. Genus, class and evaluation -/

/-- **The domains have arithmetic genus `0`.** -/
theorem p1hhObj_genus : (p1hhObj h q).dom.arithGenus = 0 := by
  by_cases h₁ : q.1.1.1 = 0
  · by_cases h₂ : q.1.1.2 = 0
    · rw [(p1hhObj_dom_u_00 h q h₁ h₂).1]; exact p1zf_genus_chain D.lab
    · rw [(p1hhObj_dom_u_01 h q h₁ h₂).1]
      have hA := p1cdAdm01 (p1cdPar_c h₂ (p1hh_half₂ q))
      exact p1zf_genus_two (fun i => p1cdZ01 (nodeSa_c q.1.1.2) (p1cdLab D.lab i))
        (fun i j e => (p1cdLab D.lab).injective (hA.inj e)) fun i p hp => hA.not_nodal _ p hp
  · by_cases h₂ : q.1.1.2 = 0
    · rw [(p1hhObj_dom_u_10 h q h₁ h₂).1]
      have hA := p1cdAdm10 (p1cdPar_c h₁ (p1hh_half₁ q))
      exact p1zf_genus_two (fun i => p1cdZ10 (nodeSa_c q.1.1.1) (p1cdLab D.lab i))
        (fun i j e => (p1cdLab D.lab).injective (hA.inj e)) fun i p hp => hA.not_nodal _ p hp
    · rw [(p1hhObj_dom_u_11 h q h₁ h₂).1]
      exact p1zf_genus_one
        (fun i => p1cdW (nodeSa_c q.1.1.1) (nodeSa_c q.1.1.2) (p1cdLab D.lab i))
        fun i j e => (p1cdLab D.lab).injective (p1cdW_injective
          (p1cdPar_c h₁ (p1hh_half₁ q)) (p1cdPar_c h₂ (p1hh_half₂ q)) e)

/-- **The maps have the class `[ℙ¹]`.** -/
theorem p1hhObj_class : P1soClass (p1hhObj h q).dom (p1hhObj h q).u := by
  obtain ⟨κ, e, ε, hR⟩ := id h
  change P1soClass ((p1hhObj5 h q).dom.forgetMarked (p1cdLab D.lab)) (p1hhObj5 h q).u
  by_cases h₁ : q.1.1.1 = 0
  · by_cases h₂ : q.1.1.2 = 0
    · rw [p1hhObj5_of_00 h q h₁ h₂]
      have h3 := fun z => p1hh_obj_area00 hR (p1hh_norm_lt q) z
      refine p1hc_class_of (D := chain3Dom D.lab) (x₀ := NTSph.comp chain3.k 0 (pt 0))
        (h3 (pt 0)).1 ?_
      intro y hy
      obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := chain3.k) y
      by_cases hv : v = 0
      · subst hv
        exact absurd (p1soK_eq'.2 (p1hh_comp_congr 0 z (pt 0))) hy
      · change Fin 3 at v
        fin_cases v
        · exact absurd rfl hv
        · exact (h3 z).2.1
        · exact (h3 z).2.2
    · rw [p1hhObj5_of_01 h q h₁ h₂]
      have h3 := fun z =>
        p1hh_obj_area01 hR hβ (p1hh_norm_lt q) h₂ (p1hh_half₂ q) (p1hh_lt₂ q) z
      refine p1hc_class_of (D := p1CDom01F D.lab q.1.1.2 h₂ (p1hh_half₂ q))
        (x₀ := (Sum.inl (pt 0) : S22)) (h3 (pt 0)).1 ?_
      rintro (y | y) hy
      · exact absurd (p1soK_eq'.2 (p1hf_inl_comp y (pt 0))) hy
      · exact (h3 y).2
  · by_cases h₂ : q.1.1.2 = 0
    · rw [p1hhObj5_of_10 h q h₁ h₂]
      have h3 := fun z =>
        p1hh_obj_area10 hR hβ (p1hh_norm_lt q) h₁ (p1hh_half₁ q) (p1hh_lt₁ q) z
      refine p1hc_class_of (D := p1CDom10F D.lab q.1.1.1 h₁ (p1hh_half₁ q))
        (x₀ := (Sum.inl (pt 0) : S22)) (h3 (pt 0)).1 ?_
      rintro (y | y) hy
      · exact absurd (p1soK_eq'.2 (p1hf_inl_comp y (pt 0))) hy
      · exact (h3 y).2
    · rw [p1hhObj5_of_11 h q h₁ h₂]
      refine p1hc_class_of
        (D := p1CDom11F D.lab q.1.1.1 q.1.1.2 h₁ (p1hh_half₁ q) h₂ (p1hh_half₂ q))
        (x₀ := (pt 0 : S2)) (p1hhOK_area11 h q h₁ h₂ (pt 0)) ?_
      intro y hy
      exact absurd (p1soK_eq'.2 ((PreconnectedSpace.connectedComponent_eq_univ (X := S2) y).trans
        (PreconnectedSpace.connectedComponent_eq_univ (X := S2) (pt 0)).symm)) hy

variable (C) in
/-- **The evaluation of the chart**: the values of `y ↦ M_{A(y)}(exp_{u₀}(η)(y))` at the marked
points of the chain. -/
def p1hhEv (D : P1hhDat) (x : (ntEuSc C) 0) (i : Fin 3) : S2 :=
  D.A.act (p1hhU C x) (p1cevPt D.lab i)

omit h in
/-- The family over `a₁ ≠ 0` at the marked points. -/
lemma p1hhC10_marked (A : P1hdTw chain3.X) {a₁ : ℂ} (h0 : a₁ ≠ 0) (ha : ‖a₁‖ < 1 / 2)
    (m : Fin 3) : p1hhC10 A a₁ (p1cdZ10 (nodeSa_c a₁) (chain3Lab m)) =
      A.c (chain3.X.marked (chain3Lab m)) := by
  have h2 : p1hhC10 A a₁ (Sum.inl (pt 0)) = p1hhCmp A 1 (pt 0) := by
    have e : p1cgSc a₁ (pt 0) = nodeU_chart.symm (nodeSa_c a₁) := by
      conv_lhs => rw [p1cd_pt0_eq]
      rw [p1cgSc_chi, mul_one]
    rw [p1hhC10_inl, e, p1hfC_circle h0 ha rfl, div_self (nodeSa_c_ne_zero a₁), ← p1cd_pt0_eq]
    rfl
  fin_cases m
  · rfl
  · rfl
  · exact h2

omit h in
/-- The family over `a₂ ≠ 0` at the marked points. -/
lemma p1hhC01_marked (A : P1hdTw chain3.X) {a₂ : ℂ} (h0 : a₂ ≠ 0) (ha : ‖a₂‖ < 1 / 2)
    (m : Fin 3) : p1hhC01 A a₂ (p1cdZ01 (nodeSa_c a₂) (chain3Lab m)) =
      A.c (chain3.X.marked (chain3Lab m)) := by
  have hc := nodeSa_c_ne_zero a₂
  have key : ∀ w : ℂ, ‖w‖ = 1 → p1hhC01 A a₂ (Sum.inr (nodeU_chart.symm (w / nodeSa_c a₂))) =
      p1hhCmp A 2 (nodeU_chart.symm w) := fun w hw => by
    have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [hw]; exact one_pos)
    rw [p1hhC01_inr, p1cg_R_chi (div_ne_zero hw0 hc), p1hfC_circle h0 ha, p1hhT2_inr]
    · congr 2
      field_simp
    · rw [norm_inv, norm_div, hw, one_div, inv_inv]
  fin_cases m
  · refine (key 1 norm_one).trans ?_
    rw [← p1cd_pt0_eq]; rfl
  · refine (key Complex.I Complex.norm_I).trans ?_
    rw [nodeSa_chi_symm_I]; rfl
  · change p1hfC (p1hhT2 A) a₂ (gwIso_R (pt 0)) = _
    rw [gwIso_R_pt0, p1hfC_unit h0 ha (by rw [nodeU_chart_pt0, norm_one]), p1hhT2_inl,
      p1cd_flip_pt0]
    rfl

omit h in
/-- The family over `a₁, a₂ ≠ 0` at the marked points. -/
lemma p1hhC11_marked (A : P1hdTw chain3.X) {a₁ a₂ : ℂ} (h0₁ : a₁ ≠ 0) (ha₁ : ‖a₁‖ < 1 / 2)
    (h0₂ : a₂ ≠ 0) (ha₂ : ‖a₂‖ < 1 / 2) (m : Fin 3) :
    p1hhC11 A a₁ a₂ (p1cdW (nodeSa_c a₁) (nodeSa_c a₂) (chain3Lab m)) =
      A.c (chain3.X.marked (chain3Lab m)) := by
  have hc := nodeSa_c_ne_zero a₂
  have hc1 := p1hf_norm_c_lt_one h0₂ ha₂
  have hc0 := p1hh_norm_c_pos a₂
  have key : ∀ w : ℂ, ‖w‖ = 1 → p1hhC11 A a₁ a₂ (nodeU_chart.symm (w * nodeSa_c a₂)) =
      p1hhCmp A 2 (nodeU_chart.symm w⁻¹) := fun w hw => by
    have hw0 : w ≠ 0 := norm_pos_iff.1 (by rw [hw]; exact one_pos)
    rw [p1hhC11, if_neg, p1cgTheta_chi a₂ (mul_ne_zero hw0 hc)]
    · congr 2
      field_simp
    · rintro (h | h)
      · exact nodeSa_chi_symm_ne _ h
      · rw [nodeSa_chi_chi_symm, norm_mul, hw, one_mul] at h
        nlinarith
  fin_cases m
  · have h := key 1 norm_one
    rw [one_mul, inv_one, ← p1cd_pt0_eq] at h
    exact h
  · have h := key (-Complex.I) (by rw [norm_neg, Complex.norm_I])
    have e : (-Complex.I)⁻¹ = Complex.I := by rw [inv_neg, Complex.inv_I, neg_neg]
    rw [e, nodeSa_chi_symm_I] at h
    exact h
  · have e : p1cdW (nodeSa_c a₁) (nodeSa_c a₂) 2 = pt 0 := p1cd_pt0_eq.symm
    change p1hhC11 A a₁ a₂ (p1cdW (nodeSa_c a₁) (nodeSa_c a₂) 2) = _
    rw [e, p1hhC11, if_pos (Or.inr (by rw [nodeU_chart_pt0, norm_one, one_pow]; exact hc1.le))]
    exact p1hhC10_marked A h0₁ ha₁ 2

/-- **The evaluation of the object of `((a₁, a₂), x)`** does not depend on `(a₁, a₂)`. -/
theorem p1hhObj_ev (hL : C.L = p1NLoc) (i : Fin 3) :
    (p1hhObj h q).u ((p1hhObj h q).dom.marked i) = p1hhEv C D q.1.2 i := by
  change (p1hhObj5 h q).u ((p1hhObj5 h q).dom.marked (p1cdLab D.lab i)) = _
  by_cases h₁ : q.1.1.1 = 0
  · by_cases h₂ : q.1.1.2 = 0
    · rw [p1hhObj5_of_00 h q h₁ h₂]; rfl
    · rw [p1hhObj5_of_01 h q h₁ h₂]
      change p1Mob (p1hhC01 D.A q.1.1.2 (p1cdZ01 (nodeSa_c q.1.1.2) (chain3Lab (D.lab i))))
        (p1cgGl01 _ β q.1.1.2 (p1cdZ01 (nodeSa_c q.1.1.2) (chain3Lab (D.lab i)))) = _
      have h3 := p1cev_core01 (κ := p1Std) hL hβ h₂ (p1hh_half₂ q) (ntocEta C q.1.2) (D.lab i)
      rw [p1hh_map01_std, p1hh_map00_std] at h3
      rw [p1hhC01_marked D.A h₂ (p1hh_half₂ q), p1hhU, h3]
      rfl
  · by_cases h₂ : q.1.1.2 = 0
    · rw [p1hhObj5_of_10 h q h₁ h₂]
      change p1Mob (p1hhC10 D.A q.1.1.1 (p1cdZ10 (nodeSa_c q.1.1.1) (chain3Lab (D.lab i))))
        (p1cgGl10 _ β q.1.1.1 (p1cdZ10 (nodeSa_c q.1.1.1) (chain3Lab (D.lab i)))) = _
      have h3 := p1cev_core10 (κ := p1Std) hL hβ h₁ (p1hh_half₁ q) (ntocEta C q.1.2) (D.lab i)
      rw [p1hh_map10_std, p1hh_map00_std] at h3
      rw [p1hhC10_marked D.A h₁ (p1hh_half₁ q), p1hhU, h3]
      rfl
    · rw [p1hhObj5_of_11 h q h₁ h₂]
      change p1Mob (p1hhC11 D.A q.1.1.1 q.1.1.2
          (p1cdW (nodeSa_c q.1.1.1) (nodeSa_c q.1.1.2) (chain3Lab (D.lab i))))
        (p1cgGl11 _ β q.1.1.1 q.1.1.2
          (p1cdW (nodeSa_c q.1.1.1) (nodeSa_c q.1.1.2) (chain3Lab (D.lab i)))) = _
      have h3 := p1cev_core11 (κ := p1Std) hL hβ h₁ (p1hh_half₁ q) h₂ (p1hh_half₂ q)
        (ntocEta C q.1.2) (D.lab i)
      rw [p1hh_map11_std, p1hh_map00_std] at h3
      rw [p1hhC11_marked D.A h₁ (p1hh_half₁ q) h₂ (p1hh_half₂ q), p1hhU, h3]
      rfl

omit h in
/-- The evaluation in terms of the one of the untwisted chart. -/
theorem p1hhEv_eq (hL : C.L = p1NLoc) (i : Fin 3) :
    p1hhEv C D q.1.2 i = p1Mob (D.A.c (p1cevPt D.lab i)) (p1cEv C p1Std D.lab q.1 i) := by
  rw [p1cEv_eq_map00 hL, p1hh_map00_std]; rfl

end Obj

end GWMemoir
