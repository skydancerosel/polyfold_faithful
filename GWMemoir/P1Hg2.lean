import GWMemoir.P1Hg1

/-!
# The charts at a twisted triple point: the data, the conditions and the objects

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and
Proposition 3.12, for a main sphere of degree one with one node and a ghost sphere with the node and
the three marked points `χ⁻¹(l), -e₂, χ⁻¹(lκ)`; `κ` is the modulus of the marked points.  The centre
is `V(y) = M_{A(y)}(u₀(y))` for a twist `A`.

* `P1hgDat`: the twist `A`, the number `l`, the centre `κ₀` and the radius `t` of the disc of the
  moduli, the radius `r` of the sections, the bound `s` of the gluing parameter, and the length `s₁`
  of the part of the necks on which `A` may vary.
* `P1hgRad D κ e ε`: the conditions, all of them equalities or inequalities for the centre and for
  the maps `exp_{u₀}(η)`:
  - the untwisted maps are objects for `‖η‖ < r` (`rad`), `δ₀ < 2π` (`wt`);
  - the areas of the centre on the two spheres are `∫ ω` and `0` (`cls_main`, `cls_ghost`);
  - `dV` is injective at the slice points `e₀` and `e₁` of the main sphere (`inj`);
  - `A` is constant for `|χ| ≤ e^{-2π(s₁ + 1)}` on both sides of the node (`flat`), and
    `s₁ + 1 ≤ R(a)/2` for `0 < |a| < s` (`thin`);
  - `M_{A(y)}` moves points at distance `< e` to points at distance `< κ ≤ 1` (`mod`), and the
    maps `exp_{u₀}(η)`, `⊕_a exp_{u₀}(η)` are `e`-close to `u₀` and to the identity (`clo0`, `clo`);
  - on the discs `d(z, e₀) ≤ ε` and `d(z, e₁) ≤ ε` the maps take the value `V(e₀)`, resp. `V(e₁)`,
    only at the centre (`sig`, `far`);
  - a Möbius map `m` with `m(e₂) = e₂` which moves `e₀` or `e₁` by more than `ε` changes `V` by at
    least `2κ` somewhere (`sep0`), and if it carries the marked points of one glued sphere to those
    of another it changes the glued centre `p1hgU` by at least `2κ` somewhere (`sep`);
  - the disc of the moduli lies in `Λ_l` (`lam`): the marked points are distinct and off the neck.
* `P1hgOK D`: such `κ`, `e`, `ε` exist.
* `P1hgPar D`: the parameters `(κ, a, η)` of the chart: `|κ - κ₀| < t`, `(a, η)` in the set `O` of
  the untwisted chart with `|a| < s`, and `η(e₀) = 0`, `η(e₁) = 0`.
* **`p1hgObj`**: the stable map of a parameter; `p1hgObj_zero_dom_u`, `p1hgObj_ne_dom_u`: its domain
  and its map in closed form; `p1hg_neck`, `p1hg_far_main`: the map on the necks and away from the
  node.  The map does not depend on `κ`, and the coordinates of the main sphere do not move with `a`
  or `κ`.
* **`p1hgObj_genus`**, **`p1hgObj_class`**: genus `0` and class `[ℙ¹]`.
* **`p1hgObj_ev`**: the evaluation at the marked points, which does not depend on `a`.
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

/-- **The data of a chart at a twisted centre** with the three marked points on the ghost sphere. -/
structure P1hgDat where
  /-- The twist. -/
  A : P1hdTw twoSpheres
  /-- The coordinate of the first marked point of the ghost sphere. -/
  l : ℂ
  /-- The modulus of the marked points at the centre. -/
  κ₀ : ℂ
  /-- The radius of the disc of the moduli. -/
  t : ℝ
  tpos : 0 < t
  /-- The radius of the sections. -/
  r : ℝ
  pos : 0 < r
  /-- The bound of the gluing parameter. -/
  s : ℝ
  spos : 0 < s
  /-- The length of the part of the necks on which the twist may vary. -/
  s₁ : ℝ

/-- The two slice points of the main sphere. -/
def P1hgSl (q : S2) : Prop := q = pt 0 ∨ q = pt 1

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)

/-- **The radius conditions** of a chart at a twisted centre, with the constants `κ`, `e`, `ε`. -/
structure P1hgRad (D : P1hgDat) (κ e ε : ℝ) : Prop where
  rad : P1NFRad hA δ h0 hmono hD p1Std D.r
  wt : δ 0 < 2 * Real.pi
  cls_main : twoSpheres.area omS2 (p1hfV D.A) (Sum.inl (pt 0)) = p1soA
  cls_ghost : twoSpheres.area omS2 (p1hfV D.A) (Sum.inr (pt 0)) = 0
  inj : ∀ q, P1hgSl q →
    Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun z : S2 => p1hfV D.A (Sum.inl z)) q)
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
  εpos : 0 ≤ ε
  far : ∀ q, P1hgSl q → ∀ z : S2, dist z q ≤ ε → P1hfFar (p1hfRho D.s₁) z
  sig : ∀ q, P1hgSl q → ∀ x : (p1NEuSc hA δ h0 hmono hD) 0, ‖x‖ < D.r →
    p1NEta hA δ h0 hmono hD x (Sum.inl q) = 0 → ∀ z : S2, dist z q ≤ ε →
    p1hfMap0 D.A (p1NEta hA δ h0 hmono hD x) (Sum.inl z) = p1hfV D.A (Sum.inl q) → z = q
  sep0 : ∀ m : HolAutS2, m.φ (pt 2) = pt 2 →
    (ε < dist (m.φ (pt 0)) (pt 0) ∨ ε < dist (m.φ (pt 1)) (pt 1)) →
    ∃ z : S2, 2 * κ ≤ dist (p1hfV D.A (Sum.inl (m.φ z))) (p1hfV D.A (Sum.inl z))
  sep : ∀ a a' : ℂ, a ≠ 0 → ‖a‖ < D.s → a' ≠ 0 → ‖a'‖ < D.s →
    ∀ k ∈ ball D.κ₀ D.t, ∀ k' ∈ ball D.κ₀ D.t, ∀ m : HolAutS2, m.φ (pt 2) = pt 2 →
    m.φ (nodeU_chart.symm (nodeSa_c a / D.l)) = nodeU_chart.symm (nodeSa_c a' / D.l) →
    m.φ (nodeU_chart.symm (nodeSa_c a / (D.l * k))) =
      nodeU_chart.symm (nodeSa_c a' / (D.l * k')) →
    (ε < dist (m.φ (pt 0)) (pt 0) ∨ ε < dist (m.φ (pt 1)) (pt 1)) →
    ∃ z : S2, 2 * κ ≤ dist (p1hgU D.A a' (m.φ z)) (p1hgU D.A a z)
  lam : ∀ k ∈ ball D.κ₀ D.t, P1TripLam D.l k

/-- **The radius conditions of a chart at a twisted centre.** -/
def P1hgOK (D : P1hgDat) : Prop := ∃ κ e ε, P1hgRad hA δ h0 hmono hD D κ e ε

/-! ## 2. The parameters -/

variable (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The parameters `(κ, a, η)`** of the chart. -/
structure P1hgPar (D : P1hgDat) where
  /-- The modulus of the marked points. -/
  κ : ℂ
  /-- The gluing parameter and the section. -/
  x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ D.r
  mem : κ ∈ ball D.κ₀ D.t
  lt : ‖x.1.1‖ < D.s
  zero : p1NEta hA δ h0 hmono hD x.1.2 (Sum.inl (pt 0)) = 0

variable {hA δ h0 hmono hD hG hσ hδ0 hβ} {D : P1hgDat}

lemma p1hgPar_ext {p p' : P1hgPar hA δ h0 hmono hD hG hσ hδ0 hβ D} (h : p.κ = p'.κ)
    (h' : p.x = p'.x) : p = p' := by
  obtain ⟨κ, x, _, _, _⟩ := p
  obtain ⟨κ', x', _, _, _⟩ := p'
  obtain rfl : κ = κ' := h
  obtain rfl : x = x' := h'
  rfl

lemma p1hg_a_half (p : P1hgPar hA δ h0 hmono hD hG hσ hδ0 hβ D) : ‖p.x.1.1‖ < 1 / 2 :=
  p1to_half p.x

lemma p1hg_norm_lt (p : P1hgPar hA δ h0 hmono hD hG hσ hδ0 hβ D) : ‖p.x.1.2‖ < D.r := p1to_lt p.x

/-- The sections of the chart vanish at both slice points. -/
lemma p1hgPar_eta (p : P1hgPar hA δ h0 hmono hD hG hσ hδ0 hβ D) {q : S2} (hq : P1hgSl q) :
    p1NEta hA δ h0 hmono hD p.x.1.2 (Sum.inl q) = 0 := by
  rcases hq with rfl | rfl
  · exact p.zero
  · exact (p1NEta_spec hA δ h0 hmono hD p.x.1.2).2.2.2

/-! ## 3. The regularity and the area of the maps -/

section Maps

local notation "𝕊" => p1jcSph jStd

variable {κ e ε : ℝ} (h : P1hgRad hA δ h0 hmono hD D κ e ε)

include h in
lemma P1hgRad.ok : P1hgOK hA δ h0 hmono hD D := ⟨κ, e, ε, h⟩

include h in
/-- `A` is constant beyond the middle of the necks. -/
lemma P1hgRad.exp_le {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < D.s) :
    Real.exp (-Real.pi * glLength a) ≤ p1hfRho D.s₁ := p1hf_thin (h.thin a ha0 ha)

/-- The section `η_x`. -/
local notation "ηη" => p1NEta hA δ h0 hmono hD

include h in
/-- The maps over `a = 0` have the regularity of the objects. -/
theorem p1hg_obj_reg0 {x : (p1NEuSc hA δ h0 hmono hD) 0} (hx : ‖x‖ < D.r) :
    P1NReg0 (δ 0) (p1hfMap0 D.A (ηη x)) := by
  have h1 := (h.rad.zero x hx).1
  rw [p1hf_map0_std] at h1
  exact p1hf_reg0 D.A h0 h1

include h in
/-- The maps over `a ≠ 0` have the regularity of the objects. -/
theorem p1hg_obj_regSa (hβ : IsCutoff β) {x : (p1NEuSc hA δ h0 hmono hD) 0} (hx : ‖x‖ < D.r)
    {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (has : ‖a‖ < D.s) :
    P1NRegSa a ha0 ha (p1hfMapSa D.A β a (ηη x)) := by
  obtain ⟨⟨ζ, hN⟩, hM, -⟩ := h.rad.glu x hx
  exact p1hf_regSa h.flat (h.exp_le ha0 has) (p1NGlu_regSa hβ p1NLoc_affine p1Std ha0 ha
    (p1ng_small_of p1nf_small ha0 ha) hN hM)

include h in
/-- The glued map is `κ`-close to the glued map at the centre. -/
lemma p1hg_gl_close (hβ : IsCutoff β) {x : (p1NEuSc hA δ h0 hmono hD) 0} (hx : ‖x‖ < D.r)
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

include h in
/-- The glued map is `κ`-close to the twist of the glued sphere applied to the identity. -/
lemma p1hg_gl_U (hβ : IsCutoff β) {x : (p1NEuSc hA δ h0 hmono hD) 0} (hx : ‖x‖ < D.r)
    {a : ℂ} (ha0 : a ≠ 0) (has : ‖a‖ < D.s) (y : S2) :
    dist (p1hfGl D.A β a (p1NPre p1NLoc (ηη x)) y) (p1hgU D.A a y) < κ := by
  have h1 := h.clo hβ a ha0 has x hx y
  have h2 : dist (p1NGl β a (p1NPre p1NLoc (ηη x)) y) y < e := by
    linarith [dist_nonneg (x := p1NGl β a (p1NPre p1NLoc (ηη x)) y) (y := y)]
  unfold p1hfGl p1hgU p1hfC
  split_ifs
  · exact h.mod _ _ _ h2
  · exact h.mod _ _ _ h2

include h in
/-- **The areas over `a = 0`** are those of the centre. -/
theorem p1hg_obj_area0 (hδ0 : 0 < δ 0) {x : (p1NEuSc hA δ h0 hmono hD) 0} (hx : ‖x‖ < D.r) :
    (∀ y : S2, twoSpheres.area omS2 (p1hfMap0 D.A (ηη x)) (Sum.inl y) = p1soA) ∧
      ∀ y : S2, twoSpheres.area omS2 (p1hfMap0 D.A (ηη x)) (Sum.inr y) = 0 := by
  have key : ∀ z : twoSpheres.S, twoSpheres.area omS2 (p1hfMap0 D.A (ηη x)) z =
      twoSpheres.area omS2 (p1hfV D.A) z := fun z =>
    p1hf_area_near (p1hf_reg0_jcReg (p1hg_obj_reg0 h hx)) hδ0 h.wt.le z
      (fun y => (p1hfV_smooth D.A y).of_le (by simp))
      (fun y _ => (h.mod y _ _ (h.clo0 x hx y)).trans_le h.κle)
      fun y hy z' hz' => p1hf_nodal_eq _ z y z' hy hz'
  exact ⟨fun y => (key _).trans ((p1so_area_congr_comp (p1hf_inl_comp y (pt 0))).trans h.cls_main),
    fun y => (key _).trans ((p1so_area_congr_comp (p1hf_inr_comp y (pt 0))).trans h.cls_ghost)⟩

include h in
/-- **The area over `a ≠ 0`** is `∫ ω`. -/
theorem p1hg_obj_areaSa (hβ : IsCutoff β) {x : (p1NEuSc hA δ h0 hmono hD) 0} (hx : ‖x‖ < D.r)
    {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (has : ‖a‖ < D.s) (y : S2) :
    (nodeSa_surf a ha0 ha).area omS2 (p1hfMapSa D.A β a (ηη x)) y = p1soA := by
  have hr := p1hg_obj_regSa h hβ hx ha0 ha has
  have h00 : ‖(0 : (p1NEuSc hA δ h0 hmono hD) 0)‖ < D.r := by rw [norm_zero]; exact D.pos
  have hr0 := p1hf_gl_jcReg (p1hg_obj_regSa h hβ h00 ha0 ha has) 1
  rw [p1hf_pre_zero] at hr0
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by nlinarith [Real.pi_gt_three]
  obtain ⟨z, hz⟩ := p1hf_area_mapSa hr y
  have h1 : (𝕊).area omS2 (p1hfGl D.A β a (p1NPre p1NLoc (ηη x))) z =
      (𝕊).area omS2 (p1hfGl D.A β a p1NFold) z :=
    p1hf_area_near (p1hf_gl_jcReg hr 1) one_pos hpi z
      (fun y => p1hc_reg_C1 le_rfl hr0 y fun ⟨p, hp, _⟩ => hp)
      (fun y _ => (p1hg_gl_close h hβ hx ha0 has y).trans_le h.κle)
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

variable {κ e ε : ℝ} (h : P1hgOK hA δ h0 hmono hD D)

local notation "ηη" => p1NEta hA δ h0 hmono hD

variable (p : P1hgPar hA δ h0 hmono hD hG hσ hδ0 hβ D)

include h in
lemma p1hgOK_lam : P1TripLam D.l p.κ := let ⟨_, _, _, hR⟩ := h; hR.lam _ p.mem

include h in
lemma p1hgOK_reg0 : P1NReg0 (δ 0) (p1hfMap0 D.A (ηη p.x.1.2)) :=
  let ⟨_, _, _, hR⟩ := h
  p1hg_obj_reg0 hR (p1hg_norm_lt p)

include h hδ0 in
lemma p1hgOK_area0 : P1NArea0 (p1hfMap0 D.A (ηη p.x.1.2)) :=
  let ⟨_, _, _, hR⟩ := h
  have h1 := p1hg_obj_area0 hR hδ0 (p1hg_norm_lt p)
  ⟨fun y => (h1.1 y).symm ▸ p1soA_pos, fun y => (h1.2 y).ge⟩

include h in
lemma p1hgOK_regSa (ha0 : p.x.1.1 ≠ 0) :
    P1NRegSa p.x.1.1 ha0 (p1hg_a_half p) (p1hfMapSa D.A β p.x.1.1 (ηη p.x.1.2)) :=
  let ⟨_, _, _, hR⟩ := h
  p1hg_obj_regSa hR hβ (p1hg_norm_lt p) ha0 (p1hg_a_half p) p.lt

include h in
lemma p1hgOK_areaSa (ha0 : p.x.1.1 ≠ 0) :
    P1NAreaSa p.x.1.1 ha0 (p1hg_a_half p) (p1hfMapSa D.A β p.x.1.1 (ηη p.x.1.2)) := fun y => by
  obtain ⟨_, _, _, hR⟩ := h
  rw [p1hg_obj_areaSa hR hβ (p1hg_norm_lt p) ha0 (p1hg_a_half p) p.lt y]
  exact p1soA_pos.le

/-- The five-pointed object over `a = 0`: the slice points are the first two marked points. -/
def p1hgObj50 : StableMap omS2 5 3 (δ 0) :=
  p1toObj0 (p1hgOK_lam h p) (δ 0) (p1hfMap0 D.A (ηη p.x.1.2)) (p1hgOK_reg0 h p) (p1hgOK_area0 h p)

/-- The five-pointed object over `a ≠ 0`. -/
def p1hgObj5Sa (ha0 : p.x.1.1 ≠ 0) : StableMap omS2 5 3 (δ 0) :=
  p1toObjSa (p1hgOK_lam h p) ha0 (p1hg_a_half p) (δ 0) (p1hfMapSa D.A β p.x.1.1 (ηη p.x.1.2))
    (p1hgOK_regSa h p ha0) (p1hgOK_areaSa h p ha0)

/-- Over `a = 0` the component which is unstable without the slice points has positive area. -/
lemma p1hgObj50_stable : ∀ y, ((p1hgObj50 h p).dom.forgetMarked p1TripLab).IsUnstableComponent y →
    0 < (p1hgObj50 h p).dom.area omS2 (p1hgObj50 h p).u y := by
  rintro (y | y) hy
  · exact (p1hgOK_area0 h p).main y
  · exact absurd hy (p1to_dom0F_ghost (p1hgOK_lam h p) y)

lemma p1hgObj5Sa_stable (ha0 : p.x.1.1 ≠ 0) :
    ∀ y, ((p1hgObj5Sa h p ha0).dom.forgetMarked p1TripLab).IsUnstableComponent y →
      0 < (p1hgObj5Sa h p ha0).dom.area omS2 (p1hgObj5Sa h p ha0).u y := fun y hy =>
  absurd hy (p1to_domSaF_stable (p1hgOK_lam h p) ha0 (p1hg_a_half p) y)

/-- **The object over `a = 0`**: the nodal domain with `y ↦ M_{A(y)}(exp_{u₀}(η)(y))`. -/
def p1hgObj0 : StableMap omS2 3 3 (δ 0) :=
  (p1hgObj50 h p).forgetMarked p1TripLab (p1hgObj50_stable h p)

/-- **The object over `a ≠ 0`**: `S_a` with `y ↦ M_{C_a(y)}(⊕_a exp_{u₀}(η)(y))`, read through
`Ψ_a⁻¹`. -/
def p1hgObjSa (ha0 : p.x.1.1 ≠ 0) : StableMap omS2 3 3 (δ 0) :=
  (p1hgObj5Sa h p ha0).forgetMarked p1TripLab (p1hgObj5Sa_stable h p ha0)

open Classical in
/-- **The object of a parameter `(κ, a, η)`**, of class `(3, δ₀)` with three marked points. -/
def p1hgObj : StableMap omS2 3 3 (δ 0) :=
  if ha0 : p.x.1.1 = 0 then p1hgObj0 h p else p1hgObjSa h p ha0

theorem p1hgObj_of_zero (ha0 : p.x.1.1 = 0) : p1hgObj h p = p1hgObj0 h p := dif_pos ha0

theorem p1hgObj_of_ne (ha0 : p.x.1.1 ≠ 0) : p1hgObj h p = p1hgObjSa h p ha0 := dif_neg ha0

/-- **The domain and the map of the object over `a = 0`.** -/
theorem p1hgObj_zero_dom_u (ha0 : p.x.1.1 = 0) :
    (p1hgObj h p).dom = p1TripDom0F D.l p.κ (p1hgOK_lam h p) ∧
      HEq (p1hgObj h p).u (p1hfMap0 D.A (ηη p.x.1.2)) := by
  rw [p1hgObj_of_zero h p ha0]
  exact ⟨rfl, HEq.rfl⟩

/-- **The domain and the map of the object over `a ≠ 0`.** -/
theorem p1hgObj_ne_dom_u (ha0 : p.x.1.1 ≠ 0) :
    (p1hgObj h p).dom = p1TripDomSaF p.x.1.1 D.l p.κ ha0 (p1hg_a_half p) (p1hgOK_lam h p) ∧
      HEq (p1hgObj h p).u (p1hfMapSa D.A β p.x.1.1 (ηη p.x.1.2)) := by
  rw [p1hgObj_of_ne h p ha0]
  exact ⟨rfl, HEq.rfl⟩

/-- The domain is the one of the untwisted chart: it does not depend on the twist, and the
coordinates of its points away from the node do not move with `a` or `κ`. -/
theorem p1hgObj_dom_eq (h' : P1NFRad hA δ h0 hmono hD p1Std D.r) :
    (p1hgObj h p).dom = (p1TripObjF (p1hgOK_lam h p) h' p.x).dom := by
  by_cases ha0 : p.x.1.1 = 0
  · exact (p1hgObj_zero_dom_u h p ha0).1.trans (p1TripObjF_dom_zero _ h' p.x ha0).symm
  · exact (p1hgObj_ne_dom_u h p ha0).1.trans (p1TripObjF_dom_ne _ h' p.x ha0).symm

end Obj

/-! ## 5. The twisted map and the untwisted map -/

section Compare

variable {κ e ε : ℝ} (h : P1hgRad hA δ h0 hmono hD D κ e ε) {a : ℂ}

include h in
/-- **On the part of the neck beyond the length `s₁` on both sides the glued map is one Möbius map
applied to the untwisted glued map**, the constant value `c₀` of the twist at the node. -/
theorem p1hg_neck (ha0 : a ≠ 0) (has : ‖a‖ < D.s) (W : twoSpheres.S → S2) {y : S2}
    (hy : y ≠ -pt 2) (h1 : ‖nodeSa_c a‖ / p1hfRho D.s₁ ≤ ‖nodeU_chart y‖)
    (h2 : ‖nodeU_chart y‖ ≤ p1hfRho D.s₁) :
    p1hfGl D.A β a W y = p1Mob (D.A.c (Sum.inl (pt 2))) (p1NGl β a W y) := by
  rw [p1hfGl, p1hfC_mid h.flat (h.exp_le ha0 has) hy h1 h2]

include h in
/-- **On the main side of the neck and on the main core the glued map is the twist of the main
sphere applied to the map of the main sphere**; it does not depend on `a`. -/
theorem p1hg_far_main (hβ : IsCutoff β) (ha0 : a ≠ 0) (has : ‖a‖ < D.s)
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

/-- Where the section vanishes the map has the value of the centre. -/
theorem p1hg_map0_zero (T : P1hdTw twoSpheres) {η : Section E2 twoSpheres} {q : S2}
    (hη : η (Sum.inl q) = 0) : p1hfMap0 T η (Sum.inl q) = p1hfV T (Sum.inl q) :=
  congrArg (p1Mob (T.c (Sum.inl q))) (p1nsg_pre_of_zero p1NLoc hη)

/-- **The map over `a ≠ 0` at the image of a point of the ghost sphere off the neck** is the map
over `a = 0`. -/
theorem p1hg_mapSa_ghost (hβ : IsCutoff β) (T : P1hdTw twoSpheres) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)
    {d : ℝ} {η : Section E2 twoSpheres} {ζ : twoSpheres.S → E2} (hN : P1NGluNeck 1 d η ζ) {p : S2}
    (hp : ¬ nodeSa_disc p) :
    p1hfMapSa T β a η (nodeSa_mob (nodeSa_c a) (nodeU_chart.symm (nodeSa_c a * sig p))) =
      p1hfMap0 T η (Sum.inr p) := by
  have h1 := p1cg_gl_core2 hβ ha0 ha (p1NPre p1NLoc η) p hp (by
    have := (p1ng_pre_inr p1NLoc_affine hN p).1
    intro e
    rw [e] at this
    rw [p1ngA_source] at this
    exact this rfl)
  rw [nodeSa_Phi_core2] at h1
  rw [p1hfMapSa, p1ng_mobInv_eq ha0 ha rfl, p1hfGl, h1, p1hfC, if_neg, p1cgTheta_core2 a hp]
  · rfl
  rintro (h | h)
  · exact nodeSa_chi_symm_ne _ h
  · rw [nodeSa_chi_chi_symm] at h
    have h2 := nodeSa_norm_core2 a hp
    have h3 : ‖nodeSa_c a * sig p‖ ^ 2 < ‖nodeSa_c a‖ := by
      refine (pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero).trans_le ?_
      rw [nodeSa_norm_c, ← Real.exp_nat_mul, Real.exp_le_exp]
      have := Neck.two_le_glLength ha0 ha
      push_cast
      nlinarith [Real.pi_pos]
    exact absurd h (not_le.2 h3)

end Compare

/-! ## 6. Genus, class and evaluation -/

section Ev

variable (h : P1hgOK hA δ h0 hmono hD D) (p : P1hgPar hA δ h0 hmono hD hG hσ hδ0 hβ D)

local notation "ηη" => p1NEta hA δ h0 hmono hD

/-- **The domains have arithmetic genus `0`.** -/
theorem p1hgObj_genus : (p1hgObj h p).dom.arithGenus = 0 := by
  have hl := p1hgOK_lam h p
  by_cases ha0 : p.x.1.1 = 0
  · rw [p1hgObj_of_zero h p ha0]
    exact p1zf_genus_two (p1TripMarked _ _ ∘ p1TripLab)
      ((p1TripMarked_adm_lam hl).inj.comp p1TripLab.injective)
      fun i => (p1TripMarked_adm_lam hl).not_nodal (p1TripLab i)
  · rw [(p1hgObj_ne_dom_u h p ha0).1, p1TripDomSaF_eq_sph]
    exact p1zf_genus_one _ _

/-- **The maps have the class `[ℙ¹]`.** -/
theorem p1hgObj_class : P1soClass (p1hgObj h p).dom (p1hgObj h p).u := by
  obtain ⟨κ, e, ε, hR⟩ := id h
  by_cases ha0 : p.x.1.1 = 0
  · rw [p1hgObj_of_zero h p ha0]
    obtain ⟨h1, h2⟩ := p1hg_obj_area0 hR hδ0 (p1hg_norm_lt p)
    refine p1hc_class_of (D := p1TripDom0F D.l p.κ (p1hgOK_lam h p)) (x₀ := (Sum.inl (pt 0) : S22))
      (h1 (pt 0)) ?_
    rintro (y | y) hy
    · exact absurd (p1soK_eq'.2 (p1hf_inl_comp y (pt 0))) hy
    · exact h2 y
  · rw [p1hgObj_of_ne h p ha0]
    refine p1hc_class_of
      (D := p1TripDomSaF p.x.1.1 D.l p.κ ha0 (p1hg_a_half p) (p1hgOK_lam h p)) (x₀ := (pt 0 : S2))
      (p1hg_obj_areaSa hR hβ (p1hg_norm_lt p) ha0 (p1hg_a_half p) p.lt (pt 0)) ?_
    intro y hy
    exact absurd (p1soK_eq'.2 ((PreconnectedSpace.connectedComponent_eq_univ (X := S2) y).trans
      (PreconnectedSpace.connectedComponent_eq_univ (X := S2) (pt 0)).symm)) hy

/-- **The evaluation of the chart**: the values of `y ↦ M_{A(y)}(exp_{u₀}(η)(y))` at the points
`χ⁻¹(l), -e₂, χ⁻¹(lκ)` of the ghost sphere. -/
def p1hgEv (D : P1hgDat) (k : ℂ) (η : Section E2 twoSpheres) (i : Fin 3) : S2 :=
  p1hfMap0 D.A η (Sum.inr (![nodeU_chart.symm D.l, -pt 2, nodeU_chart.symm (D.l * k)] i))

/-- **The evaluation of the object of `(κ, a, η)`** does not depend on `a`. -/
theorem p1hgObj_ev (i : Fin 3) :
    (p1hgObj h p).u ((p1hgObj h p).dom.marked i) = p1hgEv D p.κ (ηη p.x.1.2) i := by
  obtain ⟨κ, e, ε, hR⟩ := id h
  have hl := p1hgOK_lam h p
  by_cases ha0 : p.x.1.1 = 0
  · rw [p1hgObj_of_zero h p ha0]
    exact congrArg (p1hfMap0 D.A (ηη p.x.1.2)) (p1TripMarked_lab i)
  · rw [p1hgObj_of_ne h p ha0]
    obtain ⟨ζ, hN⟩ := (hR.rad.glu p.x.1.2 (p1hg_norm_lt p)).neck
    obtain ⟨-, hd1, hd2⟩ := (p1tco_lam_iff D.l p.κ).1 hl
    have hd3 : ¬ nodeSa_disc (-pt 2 : S2) := fun hh => hh.1 rfl
    fin_cases i
    · exact p1hg_mapSa_ghost hβ D.A ha0 (p1hg_a_half p) hN hd1
    · exact p1hg_mapSa_ghost hβ D.A ha0 (p1hg_a_half p) hN hd3
    · exact p1hg_mapSa_ghost hβ D.A ha0 (p1hg_a_half p) hN hd2

/-- The evaluation in terms of the untwisted maps. -/
theorem p1hgEv_eq (k : ℂ) (η : Section E2 twoSpheres) (i : Fin 3) :
    p1hgEv D k η i =
      p1Mob (D.A.c (Sum.inr (![nodeU_chart.symm D.l, -pt 2, nodeU_chart.symm (D.l * k)] i)))
        (p1NMap0 p1NLoc p1Std η
          (Sum.inr (![nodeU_chart.symm D.l, -pt 2, nodeU_chart.symm (D.l * k)] i))) :=
  p1hf_map0_eq _ _ _

end Ev

end GWMemoir
