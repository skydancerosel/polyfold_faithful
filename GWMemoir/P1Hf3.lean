import GWMemoir.P1Hf2
import GWMemoir.P1Zf4
import GWMemoir.P1Hc4
import GWMemoir.P1EvSep

/-!
# The charts at a twisted nodal centre: the objects

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and
Proposition 3.12.  The data and the radius conditions of the chart at the twisted centre
`V(y) = M_{A(y)}(u₀(y))` on two spheres with one node, and its stable maps.

* `P1hfDat`: the twist `A`, the label of the marked point on the main sphere, the radius `r` of the
  sections, the bound `s` of the gluing parameter, and the length `s₁` of the part of the necks on
  which `A` may vary.
* `P1hfRad D κ e ε`: the conditions, all of them equalities or inequalities for the centre and for
  the maps `exp_{u₀}(η)`:
  - the untwisted maps are objects for `‖η‖ < r` (`rad`), `δ₀ < 2π` (`wt`);
  - the areas of the centre on the two spheres are `∫ ω` and `0` (`cls_main`, `cls_ghost`);
  - `dV` is injective at `e₁` (`inj`), and `V(e₁) ≠ V(e₀), V(e₂)` (`val0`, `val2`);
  - `A` is constant for `|χ| ≤ e^{-2π(s₁ + 1)}` on both sides of the node (`flat`), and
    `s₁ + 1 ≤ R(a)/2` for `0 < |a| < s` (`thin`);
  - `M_{A(y)}` moves points at distance `< e` to points at distance `< κ ≤ 1` (`mod`), and the
    maps `exp_{u₀}(η)`, `⊕_a exp_{u₀}(η)` are `e`-close to `u₀` and to the identity (`clo0`, `clo`);
  - on the disc `d(z, e₁) ≤ ε` the maps take the value `V(e₁)` only at `e₁` (`sig`, `far`);
  - a Möbius map `m` with `m(e₀) = e₀` which moves `e₂` little and `e₁` by more than `ε` changes `V`
    by at least `2κ` somewhere away from the node (`sep`); and a Möbius map which identifies the
    marked points of two glued spheres moves `e₂` little (`nod`).
* `P1hfOK D`: such `κ`, `e`, `ε` exist.
* `p1hfO D`: the set `O`, the one of the untwisted chart with the additional bound `|a| < s`.
* **`p1hfObj`**: the stable map of a point of `O`; `p1hfObj_of_zero`, `p1hfObj_of_ne`: its domain
  and its map in closed form; **`p1hf_map_eq`**: the map of the object is `y ↦ M_{C(y)}(w(y))` with
  `w` the untwisted map; `p1hf_neck`: on the necks `C` is one constant.
* **`p1hfObj_genus`**, **`p1hfObj_class`**: genus `0` and class `[ℙ¹]`.
* **`p1hfObj_ev`**: the evaluation at the marked points.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. The data and the conditions -/

/-- **The data of a chart at a twisted centre** on two spheres with one node. -/
structure P1hfDat where
  /-- The twist. -/
  A : P1hdTw twoSpheres
  /-- The label which determines the position of the three marked points. -/
  lab : Fin 3
  /-- The radius of the sections. -/
  r : ℝ
  pos : 0 < r
  /-- The bound of the gluing parameter. -/
  s : ℝ
  spos : 0 < s
  /-- The length of the part of the necks on which the twist may vary. -/
  s₁ : ℝ

/-- The radius `e^{-2π(s₁ + 1)}` of the discs on which the twist is constant. -/
def p1hfRho (s₁ : ℝ) : ℝ := Real.exp (-2 * Real.pi * (s₁ + 1))

lemma p1hfRho_pos (s₁ : ℝ) : 0 < p1hfRho s₁ := Real.exp_pos _

/-- **`s₁ + 1 ≤ R(a)/2` says that the neck is thinner than the discs of constancy.** -/
lemma p1hf_thin {s₁ : ℝ} {a : ℂ} (h : s₁ + 1 ≤ glLength a / 2) :
    Real.exp (-Real.pi * glLength a) ≤ p1hfRho s₁ :=
  Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])

/-- **The twisted centre** `y ↦ M_{A(y)}(u₀(y))`. -/
def p1hfV (A : P1hdTw twoSpheres) : twoSpheres.S → S2 := A.act p1NFold

lemma p1hfV_inl (A : P1hdTw twoSpheres) (y : S2) :
    p1hfV A (Sum.inl y) = p1Mob (A.c (Sum.inl y)) y := rfl

lemma p1hfV_inr (A : P1hdTw twoSpheres) (y : S2) :
    p1hfV A (Sum.inr y) = p1Mob (A.c (Sum.inr y)) (pt 2) := rfl

lemma p1hfV_smooth (A : P1hdTw twoSpheres) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1hfV A) :=
  A.act_smooth contMDiff_p1NFold

/-- The region `|χ| ≥ ρ` of the sphere, with the point `-e₂`. -/
def P1hfFar (ρ : ℝ) (z : S2) : Prop := z = -pt 2 ∨ ρ ≤ ‖nodeU_chart z‖

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **The radius conditions** of a chart at a twisted centre, with the constants `κ`, `e`, `ε`. -/
structure P1hfRad (D : P1hfDat) (κ e ε : ℝ) : Prop where
  rad : P1NFRad hA δ h0 hmono hD p1Std D.r
  wt : δ 0 < 2 * Real.pi
  cls_main : twoSpheres.area omS2 (p1hfV D.A) (Sum.inl (pt 0)) = p1soA
  cls_ghost : twoSpheres.area omS2 (p1hfV D.A) (Sum.inr (pt 0)) = 0
  inj : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV D.A (Sum.inl z)) (pt 1))
  val0 : p1hfV D.A (Sum.inl (pt 1)) ≠ p1hfV D.A (Sum.inl (pt 0))
  val2 : p1hfV D.A (Sum.inl (pt 1)) ≠ p1hfV D.A (Sum.inl (pt 2))
  len : 0 ≤ D.s₁
  flat : P1hfFlat D.A (p1hfRho D.s₁)
  thin : ∀ a : ℂ, a ≠ 0 → ‖a‖ < D.s → D.s₁ + 1 ≤ glLength a / 2
  κpos : 0 < κ
  κle : κ ≤ 1
  mod : ∀ (y : twoSpheres.S) (w w' : S2), dist w w' < e →
    dist (p1Mob (D.A.c y) w) (p1Mob (D.A.c y) w') < κ
  clo0 : ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < D.r → ∀ y : twoSpheres.S,
    dist (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) y) (p1NFold y) < e
  clo : ∀ {β : ℝ → ℝ}, IsCutoff β → ∀ a : ℂ, a ≠ 0 → ‖a‖ < D.s →
    ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < D.r → ∀ y : S2,
      dist (p1NGl β a (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x)) y) y < e / 2
  far : ∀ z : S2, dist z (pt 1) ≤ ε → P1hfFar (p1hfRho D.s₁) z
  sig : ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < D.r → ∀ z : S2, dist z (pt 1) ≤ ε →
    p1hfMap0 D.A (p1NEta hA δ h0 hmono hD x) (Sum.inl z) = p1hfV D.A (Sum.inl (pt 1)) → z = pt 1
  sep : ∀ m : HolAutS2, m.φ (pt 0) = pt 0 → dist (m.φ (pt 2)) (pt 2) ≤ p1hfRho D.s₁ →
    dist (m.ψ (pt 2)) (pt 2) ≤ p1hfRho D.s₁ → ε < dist (m.φ (pt 1)) (pt 1) →
    ∃ z, P1hfFar (p1hfRho D.s₁) z ∧ P1hfFar (p1hfRho D.s₁) (m.φ z) ∧
      2 * κ ≤ dist (p1hfV D.A (Sum.inl (m.φ z))) (p1hfV D.A (Sum.inl z))
  nod : ∀ a a' : ℂ, a ≠ 0 → ‖a‖ < D.s → a' ≠ 0 → ‖a'‖ < D.s → ∀ m : HolAutS2,
    m.φ (pt 0) = pt 0 → m.φ (nodeU_chart.symm (nodeSa_c a)) = nodeU_chart.symm (nodeSa_c a') →
    m.φ (nodeU_chart.symm (nodeSa_c a * -Complex.I)) =
      nodeU_chart.symm (nodeSa_c a' * -Complex.I) →
    dist (m.φ (pt 2)) (pt 2) ≤ p1hfRho D.s₁

/-- **The radius conditions of a chart at a twisted centre.** -/
def P1hfOK (D : P1hfDat) : Prop := ∃ κ e ε, P1hfRad hA δ h0 hmono hD D κ e ε

/-! ## 2. The set `O` -/

variable (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The set `O`** of the chart: the one of the untwisted chart with the bound `|a| < s`. -/
def p1hfO (D : P1hfDat) : Set (((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0) :=
  p1NO hA δ h0 hmono hD hG hσ hδ0 hβ D.r ∩ {x | ‖x.1‖ < D.s}

variable {hA δ h0 hmono hD hG hσ hδ0 hβ} {D : P1hfDat}

/-- A point of `O` as a point of the set `O` of the untwisted chart. -/
def p1hfOld (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D) :
    p1NO hA δ h0 hmono hD hG hσ hδ0 hβ D.r := ⟨x.1, x.2.1⟩

@[simp] lemma p1hfOld_val (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D) : (p1hfOld x).1 = x.1 := rfl

lemma p1hf_a_half (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D) : ‖x.1.1‖ < 1 / 2 :=
  saA1_half hG ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2.1).1

lemma p1hf_a_lt (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D) : ‖x.1.1‖ < D.s := x.2.2

lemma p1hf_norm_lt (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D) : ‖x.1.2‖ < D.r :=
  ((mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).1 x.2.1).2.2

/-! ## 3. The regularity and the area of the maps -/

section Maps

local notation "𝕊" => p1jcSph jStd

variable {κ e ε : ℝ} (h : P1hfRad hA δ h0 hmono hD D κ e ε)

include h in
lemma P1hfRad.ok : P1hfOK hA δ h0 hmono hD D := ⟨κ, e, ε, h⟩

include h in
/-- `A` is constant beyond the middle of the necks. -/
lemma P1hfRad.exp_le {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < D.s) :
    Real.exp (-Real.pi * glLength a) ≤ p1hfRho D.s₁ := p1hf_thin (h.thin a ha0 ha)

/-- The section `η_x`. -/
local notation "ηη" => p1NEta hA δ h0 hmono hD

lemma p1hf_pre_zero : p1NPre p1NLoc (ηη 0) = p1NFold := by
  rw [← p1hf_map0_std, p1NEta_zero, p1NMap0_zero]
  exact funext fun y => p1Mob_std _

include h in
/-- The maps over `a = 0` have the regularity of the objects. -/
theorem p1hf_obj_reg0 {x : (p1NEuSc hA δ h0 hmono hD) 0} (hx : ‖x‖ < D.r) :
    P1NReg0 (δ 0) (p1hfMap0 D.A (ηη x)) := by
  have h1 := (h.rad.zero x hx).1
  rw [p1hf_map0_std] at h1
  exact p1hf_reg0 D.A h0 h1

include h in
/-- The maps over `a ≠ 0` have the regularity of the objects. -/
theorem p1hf_obj_regSa (hβ : IsCutoff β) {x : (p1NEuSc hA δ h0 hmono hD) 0} (hx : ‖x‖ < D.r)
    {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (has : ‖a‖ < D.s) :
    P1NRegSa a ha0 ha (p1hfMapSa D.A β a (ηη x)) := by
  obtain ⟨⟨ζ, hN⟩, hM, -⟩ := h.rad.glu x hx
  exact p1hf_regSa h.flat (h.exp_le ha0 has) (p1NGlu_regSa hβ p1NLoc_affine p1Std ha0 ha
    (p1ng_small_of p1nf_small ha0 ha) hN hM)

lemma p1hf_reg0_jcReg {d : ℝ} {u : twoSpheres.S → S2} (h : P1NReg0 d u) : P1jcReg twoSpheres 3 d u :=
  ⟨h.continuous, fun p hp x hx => h.nodal x ⟨p, hp, hx⟩,
    fun x hx => h.regular x fun ⟨p, hp, hxp⟩ => hx p hp hxp⟩

/-- The glued map in the coordinate before the Möbius normalization is regular, if the map on the
sphere model of `S_a` is. -/
theorem p1hf_gl_jcReg {T : P1hdTw twoSpheres} {a : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2}
    {η : Section E2 twoSpheres} (hr : P1NRegSa a ha0 ha (p1hfMapSa T β a η)) (d : ℝ) :
    P1jcReg 𝕊 3 d (p1hfGl T β a (p1NPre p1NLoc η)) := by
  have h1 : P1jcReg 𝕊 3 d (p1hfMapSa T β a η) :=
    ⟨hr.continuous, fun p hp => absurd hp (Set.notMem_empty p), fun x _ => hr.regular x⟩
  have h2 := p1hc_reg_comp (p1hfIso (p1pqMinv ha0 ha).symm) h1
  have e : (fun y => p1hfMapSa T β a η ((p1hfIso (p1pqMinv ha0 ha).symm).φ y)) =
      p1hfGl T β a (p1NPre p1NLoc η) := funext fun y => by
    change p1hfGl T β a (p1NPre p1NLoc η) (nodeSa_mobInv (nodeSa_c a) ((p1pqMinv ha0 ha).ψ y)) = _
    rw [← p1pqMinv_φ ha0 ha, HolAutS2.right]
  rwa [e] at h2

/-- The area over `S_a` is the area over the sphere before the normalization. -/
theorem p1hf_area_mapSa {T : P1hdTw twoSpheres} {a : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2}
    {η : Section E2 twoSpheres} (hr : P1NRegSa a ha0 ha (p1hfMapSa T β a η)) (y : S2) :
    ∃ z, (nodeSa_surf a ha0 ha).area omS2 (p1hfMapSa T β a η) y =
      (𝕊).area omS2 (p1hfGl T β a (p1NPre p1NLoc η)) z := by
  have h1 := p1hf_gl_jcReg hr 1
  have h2 := p1hc_area_comp (p1hfIso (p1pqMinv ha0 ha)) le_rfl one_pos
    (by nlinarith [Real.pi_gt_three]) h1 y
  refine ⟨_, Eq.trans ?_ h2⟩
  have e : (fun y => p1hfGl T β a (p1NPre p1NLoc η) ((p1hfIso (p1pqMinv ha0 ha)).φ y)) =
      p1hfMapSa T β a η := funext fun y => by
    change p1hfGl T β a (p1NPre p1NLoc η) ((p1pqMinv ha0 ha).φ y) = _
    rw [p1pqMinv_φ]; rfl
  rw [e]
  rfl

include h in
/-- The glued map is `κ`-close to the glued map at the centre. -/
lemma p1hf_gl_close (hβ : IsCutoff β) {x : (p1NEuSc hA δ h0 hmono hD) 0} (hx : ‖x‖ < D.r)
    {a : ℂ} (ha0 : a ≠ 0) (has : ‖a‖ < D.s) (y : S2) :
    dist (p1hfGl D.A β a (p1NPre p1NLoc (ηη x)) y) (p1hfGl D.A β a p1NFold y) < κ := by
  have h1 := h.clo hβ a ha0 has x hx y
  have h2 := h.clo hβ a ha0 has 0 (by rw [norm_zero]; exact D.pos) y
  rw [p1hf_pre_zero] at h2
  have h3 : dist (p1NGl β a (p1NPre p1NLoc (ηη x)) y) (p1NGl β a p1NFold y) < e :=
    (dist_triangle_right _ _ y).trans_lt (by linarith)
  unfold p1hfGl p1hfC
  split_ifs
  · exact h.mod _ _ _ h3
  · exact h.mod _ _ _ h3

lemma p1hf_inl_comp (y y' : S2) : connectedComponent (Sum.inl y : twoSpheres.S) =
    connectedComponent (Sum.inl y' : twoSpheres.S) :=
  (connectedComponent_inl y).trans (connectedComponent_inl y').symm

lemma p1hf_inr_comp (y y' : S2) : connectedComponent (Sum.inr y : twoSpheres.S) =
    connectedComponent (Sum.inr y' : twoSpheres.S) :=
  (connectedComponent_inr y).trans (connectedComponent_inr y').symm

lemma p1hf_nodal {z : S22} (hz : z ∈ twoSpheres.nodalPts) :
    z = Sum.inl (pt 2) ∨ z = Sum.inr (pt 2) := by
  obtain ⟨p, hp, hz⟩ := hz
  have hp' : p = s((Sum.inl (pt 2) : S22), Sum.inr (pt 2)) := hp
  rw [hp'] at hz
  exact Sym2.mem_iff.1 hz

/-- The value of the centre does not matter at the nodal points of one component. -/
lemma p1hf_nodal_eq (g : S22 → S2) (x y z : S22) (hy : y ∈ twoSpheres.nodalPts ∩
    connectedComponent (α := twoSpheres.S) x) (hz : z ∈ twoSpheres.nodalPts ∩
    connectedComponent (α := twoSpheres.S) x) : g y = g z := by
  have hl : ∀ w : S2, connectedComponent (Sum.inl w : S22) = range Sum.inl := connectedComponent_inl
  have hr : ∀ w : S2, connectedComponent (Sum.inr w : S22) = range Sum.inr := connectedComponent_inr
  have e1 : y ∈ connectedComponent (x : S22) := hy.2
  have e2 : z ∈ connectedComponent (x : S22) := hz.2
  rcases x with x | x
  · rw [hl] at e1 e2
    rcases p1hf_nodal hy.1 with rfl | rfl <;> rcases p1hf_nodal hz.1 with rfl | rfl <;> simp_all
  · rw [hr] at e1 e2
    rcases p1hf_nodal hy.1 with rfl | rfl <;> rcases p1hf_nodal hz.1 with rfl | rfl <;> simp_all

include h in
/-- **The areas over `a = 0`** are those of the centre. -/
theorem p1hf_obj_area0 (hδ0 : 0 < δ 0) {x : (p1NEuSc hA δ h0 hmono hD) 0} (hx : ‖x‖ < D.r) :
    (∀ y : S2, twoSpheres.area omS2 (p1hfMap0 D.A (ηη x)) (Sum.inl y) = p1soA) ∧
      ∀ y : S2, twoSpheres.area omS2 (p1hfMap0 D.A (ηη x)) (Sum.inr y) = 0 := by
  have key : ∀ z : twoSpheres.S, twoSpheres.area omS2 (p1hfMap0 D.A (ηη x)) z =
      twoSpheres.area omS2 (p1hfV D.A) z := fun z =>
    p1hf_area_near (p1hf_reg0_jcReg (p1hf_obj_reg0 h hx)) hδ0 h.wt.le z
      (fun y => (p1hfV_smooth D.A y).of_le (by simp))
      (fun y _ => (h.mod y _ _ (h.clo0 x hx y)).trans_le h.κle)
      fun y hy z' hz' => p1hf_nodal_eq _ z y z' hy hz'
  exact ⟨fun y => (key _).trans ((p1so_area_congr_comp (p1hf_inl_comp y (pt 0))).trans h.cls_main),
    fun y => (key _).trans ((p1so_area_congr_comp (p1hf_inr_comp y (pt 0))).trans h.cls_ghost)⟩

include h in
/-- **The area over `a ≠ 0`** is `∫ ω`. -/
theorem p1hf_obj_areaSa (hβ : IsCutoff β) {x : (p1NEuSc hA δ h0 hmono hD) 0} (hx : ‖x‖ < D.r)
    {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (has : ‖a‖ < D.s) (y : S2) :
    (nodeSa_surf a ha0 ha).area omS2 (p1hfMapSa D.A β a (ηη x)) y = p1soA := by
  have hr := p1hf_obj_regSa h hβ hx ha0 ha has
  have h00 : ‖(0 : (p1NEuSc hA δ h0 hmono hD) 0)‖ < D.r := by rw [norm_zero]; exact D.pos
  have hr0 := p1hf_gl_jcReg (p1hf_obj_regSa h hβ h00 ha0 ha has) 1
  rw [p1hf_pre_zero] at hr0
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
  obtain ⟨z, hz⟩ := p1hf_area_mapSa hr y
  have h1 : (𝕊).area omS2 (p1hfGl D.A β a (p1NPre p1NLoc (ηη x))) z =
      (𝕊).area omS2 (p1hfGl D.A β a p1NFold) z :=
    p1hf_area_near (p1hf_gl_jcReg hr 1) one_pos hpi z
      (fun y => p1hc_reg_C1 le_rfl hr0 y fun ⟨p, hp, _⟩ => hp)
      (fun y _ => (p1hf_gl_close h hβ hx ha0 has y).trans_le h.κle)
      fun y hy => absurd hy.1 fun ⟨p, hp, _⟩ => hp
  rw [hz, h1, p1hf_area_centre hβ h.flat (h.exp_le ha0 has) (hr0.adm le_rfl one_pos hpi)
    hr0.continuous]
  have e1 := (p1so_area_congr_comp (X := twoSpheres) (u := p1hfV D.A)
    (p1hf_inl_comp z (pt 0))).trans h.cls_main
  have e2 := (p1so_area_congr_comp (X := twoSpheres) (u := p1hfV D.A)
    (p1hf_inr_comp z (pt 0))).trans h.cls_ghost
  change twoSpheres.area omS2 (p1hfV D.A) _ + twoSpheres.area omS2 (p1hfV D.A) _ = _
  rw [e1, e2, add_zero]

end Maps

/-! ## 4. The object map -/

section Obj

variable {κ e ε : ℝ} (h : P1hfOK hA δ h0 hmono hD D)

local notation "ηη" => p1NEta hA δ h0 hmono hD

include h in
lemma p1hfOK_reg0 (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D) :
    P1NReg0 (δ 0) (p1hfMap0 D.A (ηη x.1.2)) :=
  let ⟨_, _, _, hR⟩ := h
  p1hf_obj_reg0 hR (p1hf_norm_lt x)

include h hδ0 in
lemma p1hfOK_area0 (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D) :
    P1NArea0 (p1hfMap0 D.A (ηη x.1.2)) :=
  let ⟨_, _, _, hR⟩ := h
  have h1 := p1hf_obj_area0 hR hδ0 (p1hf_norm_lt x)
  ⟨fun y => (h1.1 y).symm ▸ p1soA_pos, fun y => (h1.2 y).ge⟩

include h in
lemma p1hfOK_regSa (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D) (ha0 : x.1.1 ≠ 0) :
    P1NRegSa x.1.1 ha0 (p1hf_a_half x) (p1hfMapSa D.A β x.1.1 (ηη x.1.2)) :=
  let ⟨_, _, _, hR⟩ := h
  p1hf_obj_regSa hR hβ (p1hf_norm_lt x) ha0 (p1hf_a_half x) (p1hf_a_lt x)

include h in
lemma p1hfOK_areaSa (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D) (ha0 : x.1.1 ≠ 0) :
    P1NAreaSa x.1.1 ha0 (p1hf_a_half x) (p1hfMapSa D.A β x.1.1 (ηη x.1.2)) := fun y => by
  obtain ⟨_, _, _, hR⟩ := h
  rw [p1hf_obj_areaSa hR hβ (p1hf_norm_lt x) ha0 (p1hf_a_half x) (p1hf_a_lt x) y]
  exact p1soA_pos.le

/-- **The object over `a = 0`**: the nodal domain with `y ↦ M_{A(y)}(exp_{u₀}(η)(y))`. -/
def p1hfObj0 (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D) : StableMap omS2 3 3 (δ 0) :=
  p1NObj0 D.lab (δ 0) (p1hfMap0 D.A (ηη x.1.2)) (p1hfOK_reg0 h x) (p1hfOK_area0 h x)

/-- **The object over `a ≠ 0`**: `S_a` with `y ↦ M_{C_a(y)}(⊕_a exp_{u₀}(η)(y))`, read through
`Ψ_a⁻¹`. -/
def p1hfObjSa (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D) (ha0 : x.1.1 ≠ 0) :
    StableMap omS2 3 3 (δ 0) :=
  p1NObjSa D.lab x.1.1 ha0 (p1hf_a_half x) (δ 0) (p1hfMapSa D.A β x.1.1 (ηη x.1.2))
    (p1hfOK_regSa h x ha0) (p1hfOK_areaSa h x ha0)

open Classical in
/-- **The object of a point `x = (a, η)` of `O`**, of class `(3, δ₀)` with three marked points. -/
def p1hfObj (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D) : StableMap omS2 3 3 (δ 0) :=
  if ha0 : x.1.1 = 0 then p1hfObj0 h x else p1hfObjSa h x ha0

variable (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D)

theorem p1hfObj_of_zero (ha0 : x.1.1 = 0) : p1hfObj h x = p1hfObj0 h x := dif_pos ha0

theorem p1hfObj_of_ne (ha0 : x.1.1 ≠ 0) : p1hfObj h x = p1hfObjSa h x ha0 := dif_neg ha0

/-- The domain and the map of the object over `a = 0`. -/
theorem p1hfObj_zero_dom_u (ha0 : x.1.1 = 0) :
    (p1hfObj h x).dom = p1NDom0 D.lab ∧ HEq (p1hfObj h x).u (p1hfMap0 D.A (ηη x.1.2)) := by
  rw [p1hfObj_of_zero h x ha0]
  exact ⟨rfl, HEq.rfl⟩

/-- The domain and the map of the object over `a ≠ 0`. -/
theorem p1hfObj_ne_dom_u (ha0 : x.1.1 ≠ 0) :
    (p1hfObj h x).dom = p1NDomSa D.lab x.1.1 ha0 (p1hf_a_half x) ∧
      HEq (p1hfObj h x).u (p1hfMapSa D.A β x.1.1 (ηη x.1.2)) := by
  rw [p1hfObj_of_ne h x ha0]
  exact ⟨rfl, HEq.rfl⟩

/-- The domain is the one of the untwisted chart: it does not depend on the twist, and the
coordinates of its points do not move with `a`. -/
theorem p1hfObj_dom_eq (h' : P1NFRad hA δ h0 hmono hD p1Std D.r) :
    (p1hfObj h x).dom = (p1nfObj D.lab h' (p1hfOld x)).dom := by
  by_cases ha0 : x.1.1 = 0
  · exact (p1hfObj_zero_dom_u h x ha0).1.trans
      (p1nfObj_zero_dom_u D.lab h' (p1hfOld x) ha0).1.symm
  · exact (p1hfObj_ne_dom_u h x ha0).1.trans (p1nfObj_ne_dom_u D.lab h' (p1hfOld x) ha0).1.symm

end Obj

/-! ## 5. The twisted map and the untwisted map -/

section Compare

/-- **Over `a = 0` the map is the untwisted map followed by `M_{A(y)}`.** -/
theorem p1hf_map0_eq (T : P1hdTw twoSpheres) (η : Section E2 twoSpheres) (y : twoSpheres.S) :
    p1hfMap0 T η y = p1Mob (T.c y) (p1NMap0 p1NLoc p1Std η y) := by
  rw [p1hf_map0_std]; rfl

/-- **Over `a ≠ 0` the map is the untwisted map followed by `M_{C_a(y)}`.** -/
theorem p1hf_mapSa_eq (T : P1hdTw twoSpheres) (β : ℝ → ℝ) (a : ℂ) (η : Section E2 twoSpheres)
    (y : S2) : p1hfMapSa T β a η y =
      p1Mob (p1hfC T a (nodeSa_mobInv (nodeSa_c a) y)) (p1NMapSa p1NLoc p1Std β a η y) := by
  rw [p1hf_mapSa_std]; rfl

variable {κ e ε : ℝ} (h : P1hfRad hA δ h0 hmono hD D κ e ε) {a : ℂ}

include h in
/-- **On the part of the neck beyond the length `s₁` on both sides the glued map is one Möbius map
applied to the untwisted glued map**, the constant value `c₀` of the twist at the node. -/
theorem p1hf_neck (ha0 : a ≠ 0) (has : ‖a‖ < D.s) (W : twoSpheres.S → S2) {y : S2}
    (hy : y ≠ -pt 2) (h1 : ‖nodeSa_c a‖ / p1hfRho D.s₁ ≤ ‖nodeU_chart y‖)
    (h2 : ‖nodeU_chart y‖ ≤ p1hfRho D.s₁) :
    p1hfGl D.A β a W y = p1Mob (D.A.c (Sum.inl (pt 2))) (p1NGl β a W y) := by
  rw [p1hfGl, p1hfC_mid h.flat (h.exp_le ha0 has) hy h1 h2]

include h in
/-- **On the main side of the neck and on the main core the glued map is the twist of the main
sphere applied to the map of the main sphere**; it does not depend on `a`. -/
theorem p1hf_far_main (hβ : IsCutoff β) (ha0 : a ≠ 0) (has : ‖a‖ < D.s)
    (W : twoSpheres.S → S2) {y : S2} (hy : P1hfFar (p1hfRho D.s₁) y) :
    p1hfGl D.A β a W y = D.A.act W (Sum.inl y) := by
  have hρ := h.exp_le ha0 has
  have hpos := Real.exp_pos (-Real.pi * glLength a)
  change p1Mob (p1hfC D.A a y) _ = _
  rw [p1hfC_main h.flat hρ (hy.imp id fun h' => (p1hf_c_div_lt hρ).le.trans h')]
  have e1 : p1NGl β a W y = W (Sum.inl y) := by
    by_cases h' : y = -pt 2
    · exact if_pos (Or.inl h')
    · have h2 := hρ.trans (hy.resolve_left h')
      exact p1NGl_of_one W (nodeSec_b_eq_one hβ (norm_pos_iff.1 (hpos.trans_le h2)) h2)
  rw [e1]; rfl

end Compare

/-! ## 6. Genus, class and evaluation -/

section Ev

variable (h : P1hfOK hA δ h0 hmono hD D) (x : p1hfO hA δ h0 hmono hD hG hσ hδ0 hβ D)

local notation "ηη" => p1NEta hA δ h0 hmono hD

/-- **The domains have arithmetic genus `0`.** -/
theorem p1hfObj_genus : (p1hfObj h x).dom.arithGenus = 0 := by
  by_cases ha0 : x.1.1 = 0
  · rw [p1hfObj_of_zero h x ha0]
    exact p1zf_genus_two (fun i => twoSpheres.marked (p1NLab D.lab i))
      (fun i j e => (p1NLab D.lab).injective (twoSpheres.marked.injective e))
      fun i p hp => twoSpheres.marked_not_nodal _ p hp
  · rw [p1hfObj_of_ne h x ha0]
    exact p1zf_genus_one (fun i => nodeSa_marked x.1.1 (p1NLab D.lab i))
      fun i j e => (p1NLab D.lab).injective (nodeSa_marked_injective ha0 (p1hf_a_half x) e)

/-- **The maps have the class `[ℙ¹]`.** -/
theorem p1hfObj_class : P1soClass (p1hfObj h x).dom (p1hfObj h x).u := by
  obtain ⟨κ, e, ε, hR⟩ := id h
  by_cases ha0 : x.1.1 = 0
  · rw [p1hfObj_of_zero h x ha0]
    obtain ⟨h1, h2⟩ := p1hf_obj_area0 hR hδ0 (p1hf_norm_lt x)
    refine p1hc_class_of (D := p1NDom0 D.lab) (x₀ := (Sum.inl (pt 0) : S22)) (h1 (pt 0)) ?_
    rintro (y | y) hy
    · exact absurd (p1soK_eq'.2 (p1hf_inl_comp y (pt 0))) hy
    · exact h2 y
  · rw [p1hfObj_of_ne h x ha0]
    refine p1hc_class_of (D := p1NDomSa D.lab x.1.1 ha0 (p1hf_a_half x)) (x₀ := (pt 0 : S2))
      (p1hf_obj_areaSa hR hβ (p1hf_norm_lt x) ha0 (p1hf_a_half x) (p1hf_a_lt x) (pt 0)) ?_
    intro y hy
    exact absurd (p1soK_eq'.2 ((PreconnectedSpace.connectedComponent_eq_univ (X := S2) y).trans
      (PreconnectedSpace.connectedComponent_eq_univ (X := S2) (pt 0)).symm)) hy

variable (hA δ h0 hmono hD) in
/-- **The evaluation of the chart**: the values of `y ↦ M_{A(y)}(exp_{u₀}(η)(y))` at the marked
points of the nodal domain. -/
def p1hfEv (D : P1hfDat) (y : (p1NEuSc hA δ h0 hmono hD) 0) (i : Fin 3) : S2 :=
  p1hfMap0 D.A (ηη y) ((p1NDom0 D.lab).marked i)

/-- **The evaluation of the object of `(a, η)`** does not depend on `a`. -/
theorem p1hfObj_ev (i : Fin 3) :
    (p1hfObj h x).u ((p1hfObj h x).dom.marked i) = p1hfEv hA δ h0 hmono hD D x.1.2 i := by
  obtain ⟨κ, e, ε, hR⟩ := id h
  by_cases ha0 : x.1.1 = 0
  · rw [p1hfObj_of_zero h x ha0]; rfl
  · rw [p1hfObj_of_ne h x ha0]
    obtain ⟨ζ, hN⟩ := (hR.rad.glu x.1.2 (p1hf_norm_lt x)).neck
    change p1hfMapSa D.A β x.1.1 (ηη x.1.2)
      ((p1NDomSa D.lab x.1.1 ha0 (p1hf_a_half x)).marked i) = p1hfMap0 D.A (ηη x.1.2) _
    rcases p1nf_label_cases D.lab i with rfl | rfl | rfl
    · rw [p1NDomSa_marked_main, p1NDom0_marked_main]
      exact p1hfMapSa_main hβ ha0 (p1hf_a_half x) _
    · rw [p1NDomSa_marked_ghost0, p1NDom0_marked_ghost0]
      exact p1hfMapSa_ghost0 hβ ha0 (p1hf_a_half x) hN
    · rw [p1NDomSa_marked_ghost1, p1NDom0_marked_ghost1]
      exact p1hfMapSa_ghost1 hβ ha0 (p1hf_a_half x) hN

/-- The evaluation in terms of the one of the untwisted chart. -/
theorem p1hfEv_eq (y : (p1NEuSc hA δ h0 hmono hD) 0) (i : Fin 3) :
    p1hfEv hA δ h0 hmono hD D y i =
      p1Mob (D.A.c ((p1NDom0 D.lab).marked i)) (p1nfEv hA δ h0 hmono hD D.lab p1Std y i) :=
  p1hf_map0_eq _ _ _

/-- At the stabilization point every map of the chart has the value `V(e₁)` of the centre. -/
theorem p1hf_map0_sigma (T : P1hdTw twoSpheres) (y : (p1NEuSc hA δ h0 hmono hD) 0) :
    p1hfMap0 T (ηη y) (Sum.inl (pt 1)) = p1hfV T (Sum.inl (pt 1)) := by
  have h1 := (p1NMap0_eta p1NLoc hA δ h0 hmono hD p1Std y).1
  refine (p1hf_map0_eq T _ _).trans (congrArg (p1Mob _) (h1.trans ?_))
  rw [← p1Mob_eval, p1Mob_std]; rfl

end Ev

end GWMemoir
