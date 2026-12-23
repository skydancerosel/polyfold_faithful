import GWMemoir.P1Kj4
import GWMemoir.P1Hk5
import GWMemoir.P1Inp20

/-!
# The transition between two families of glued maps with target maps depending on the point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 and Lemmas
3.14–3.17, for a domain with one node.  `E = E_{u₀}` with the splicing `π_a`, `W_x = ex_{u₀}(η_x)`.

* `p1kj_same_proj`: the glued map of `W_x` depends only on `π_a x`; `p1kj_same_inj`: on the image of
  `π_a` it determines `x`;
* **`p1kj_lift`**: for smooth families `Gm_y`, `Gg_y` of maps of `S²`, which are one map near the
  nodal points, and a smooth point `b`, there are an sc-smooth `X(a, x)` near `(0, x₀)` with
  `W_{X(a, x)}` obtained from `W_{x + b}` by `Gm`, `Gg` over `a` (`P1kjRel`);
* **`p1kj_lift_core`**: the same with values in the splicing core.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φ₂" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- A constant map to a smooth point is sc-smooth. -/
theorem p1kj_const {S F : ScBanach} {V : Set (S 0)} (hV : IsOpen V) {b : F 0} (hb : b ∈ F.smooth) :
    IsScSmooth V fun _ : S 0 => b := by
  refine IsScSmooth.of_contDiffOn_levels (p1nsi_isScDomain hV) (fun m _ _ => ?_) fun m => ?_
  · obtain ⟨y, hy⟩ := F.mem_smooth_iff.1 hb m
    exact ⟨y, hy⟩
  · obtain ⟨y, hy⟩ := F.mem_smooth_iff.1 hb m
    exact contDiffOn_const.congr fun x _ => levelMap_eq_of_toBase_eq (y := y) hy

section Two

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (h1 : ∀ j, A.s0 j = 1)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηA" => p1NEta hA δ h0 hmono hD

/-- The map `ex_{u₀}(η_x)` of a point `x ∈ E_{u₀}`. -/
abbrev p1kjW (x : (p1NEuSc hA δ h0 hmono hD) 0) : twoSpheres.S → S2 :=
  p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x)

local notation "𝐖" => p1kjW hA δ h0 hmono hD
local notation "π𝐬" => p1NProj hA δ h0 hmono hD hG hσ hβ

/-! ## 1. The glued maps and the splicing -/

lemma p1kjW_cont (x : EU 0) : Continuous (𝐖 x) :=
  p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD x).1

lemma p1kjW_src (x : EU 0) (y : S2) : 𝐖 x (Sum.inr y) ∈ (φ₂).source := p1ng1_inr_source _ _

lemma p1kjW_node (x : EU 0) : 𝐖 x (Sum.inl (pt 2)) = 𝐖 x (Sum.inr (pt 2)) :=
  p1NPre_matching p1NLoc (p1NEta_spec hA δ h0 hmono hD x).2.1

lemma p1kjW_pt (x : EU 0) : 𝐖 x (Sum.inl (pt 1)) = pt 1 := by
  have h := (p1NEta_spec hA δ h0 hmono hD x).2.2.2
  change p1NLoc.ex ⟨pt 1, p1NEta hA δ h0 hmono hD x (Sum.inl (pt 1))⟩ = pt 1
  rw [h]; exact p1NLoc.ex_zero _

/-- The section determines the point. -/
lemma p1kj_eta_inj {x x' : EU 0} (h : ηA x = ηA x') : x = x' := by
  have hr := (p1NEta_spec hA δ h0 hmono hD x).2.2.1
  have hr' := (p1NEta_spec hA δ h0 hmono hD x').2.2.1
  rw [← h] at hr'
  exact Subtype.ext (Prod.ext
    (funext fun ik => H_ext_ae ((hr.1 ik.1 ik.2).trans (hr'.1 ik.1 ik.2).symm))
    (funext fun jk => Prod.ext ((hr.2 jk.1 jk.2).1.trans (hr'.2 jk.1 jk.2).1.symm)
      (H_ext_ae (((hr.2 jk.1 jk.2).2).trans ((hr'.2 jk.1 jk.2).2).symm))))

include h1 in
/-- **The glued map depends only on `π_a x`.** -/
theorem p1kj_same_proj {r : ℝ} (hN : P1hkNeck hA δ h0 hmono hD r) {a : ℂ} (ha : ‖a‖ < saA1 hG)
    {x : EU 0} (hx : ‖x‖ < r) (hx' : ‖π𝐬 a x‖ < r) : P1kjSame β a (𝐖 (π𝐬 a x)) (𝐖 x) := by
  refine ⟨fun e => by rw [e, p1NProj_zero], fun e => funext fun y => ?_⟩
  obtain ⟨ζ, h, -⟩ := hN x hx
  obtain ⟨ζ', h', -⟩ := hN _ hx'
  exact p1inw_gl_proj hA δ h0 hmono hD hG hσ hβ h1 e ha x h h' y

include h1 in
/-- **On the image of `π_a` the glued map determines the point.** -/
theorem p1kj_same_inj {r : ℝ} (hN : P1hkNeck hA δ h0 hmono hD r) {a : ℂ} (ha : ‖a‖ < saA1 hG)
    {x x' : EU 0} (hx : ‖x‖ < r) (hx' : ‖x'‖ < r) (hp : π𝐬 a x = x) (hp' : π𝐬 a x' = x')
    (h : P1kjSame β a (𝐖 x) (𝐖 x')) : x = x' := by
  refine p1kj_eta_inj hA δ h0 hmono hD ?_
  by_cases e : a = 0
  · exact funext fun y => p1np_pre_inj (congrFun (h.1 e) y)
  · obtain ⟨ζ, hN₁, -⟩ := hN x hx
    obtain ⟨ζ', hN₂, -⟩ := hN x' hx'
    have hK := p1np_saK (hσ := hσ) (hβ := hβ) e ha x hp
    have hK' := p1np_saK (hσ := hσ) (hβ := hβ) e ha x' hp'
    obtain ⟨hc, hm, hr, -⟩ := p1NEta_spec hA δ h0 hmono hD x
    obtain ⟨hc', hm', hr', -⟩ := p1NEta_spec hA δ h0 hmono hD x'
    exact p1np_eta_eq_sa hA δ h0 hmono hβ h1 e (saA1_half hG ha) hK hK' hc hc' hm hm' hr hr' hN₁ hN₂
      (congrFun (h.2 e))

include h1 in
/-- Points with the same glued map have the same projection. -/
theorem p1kj_same_proj_eq {r : ℝ} (hN : P1hkNeck hA δ h0 hmono hD r) {a : ℂ} (ha : ‖a‖ < saA1 hG)
    {x x' : EU 0} (hx : ‖x‖ < r) (hx' : ‖x'‖ < r) (hp : ‖π𝐬 a x‖ < r) (hp' : ‖π𝐬 a x'‖ < r)
    (h : P1kjSame β a (𝐖 x) (𝐖 x')) : π𝐬 a x = π𝐬 a x' := by
  have hid : ∀ v, π𝐬 a (π𝐬 a v) = π𝐬 a v := fun v =>
    congrArg (fun T : EU 0 →L[ℝ] EU 0 => T v) (p1NProj_idem hA δ h0 hmono hD hG hσ hβ ha)
  exact p1kj_same_inj hA δ h0 hmono hD hG hσ h1 hβ hN ha hp hp' (hid x) (hid x')
    (((p1kj_same_proj hA δ h0 hmono hD hG hσ h1 hβ hN ha hx hp).trans h).trans
      (p1kj_same_proj hA δ h0 hmono hD hG hσ h1 hβ hN ha hx' hp').symm)

/-- **Maps near `W_b`**: for `x` near `0` the map `W_{x + b}` is uniformly near `W_b`. -/
theorem p1kj_W_near {b : EU 0} (hb : Continuous fun y => incD (p1NFold y) (ηA b y)) {ε : ℝ}
    (hε : 0 < ε) : ∃ r > 0, ∀ x : EU 0, ‖x‖ < r → ∀ y, dist (𝐖 (x + b) y) (𝐖 b y) < ε := by
  obtain ⟨e, he, h⟩ := p1kj_transl contMDiff_p1NFold.continuous hb hε
  obtain ⟨r, hr, H⟩ := p1c7_eta_close hA δ h0 hmono hD p1NLoc he
  refine ⟨r, hr, fun x hx y => ?_⟩
  have h2 := h y (ηA x y) (H x hx y)
  change dist (p1NLoc.ex ⟨p1NFold y, ηA (x + b) y⟩) _ < ε
  rw [p1NEta_add]
  exact h2

include hδ0 in
/-- The splicing projection of an sc-smooth map is sc-smooth. -/
lemma p1kj_proj_smooth {V : Set (((ScBanach.const ℂ).prod EU) 0)} (hV : IsOpen V)
    {X : ((ScBanach.const ℂ).prod EU) 0 → EU 0} (hX : IsScSmooth V X)
    (hVs : ∀ s ∈ V, ‖s.1‖ < saA1 hG) :
    IsScSmooth (F := EU) V fun s : ((ScBanach.const ℂ).prod EU) 0 => π𝐬 s.1 (X s) := by
  have hVd := p1nsi_isScDomain hV
  have ha : IsScSmooth (F := ScBanach.const ℂ) V
      fun s : ((ScBanach.const ℂ).prod EU) 0 => s.1 :=
    (ScBanach.prodFstOp (ScBanach.const ℂ) EU).isScSmooth hVd
  exact (p1NProj_isScSmooth hA δ h0 hmono hD hG hσ hδ0 hβ).comp hVd isScDomain_linFamU
    (ha.scPair hVd hX) hVs

/-! ## 2. The lift -/

section Lift

variable {Gm Gg : S2 → S2 → S2}
  (hGm : ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ fun p : S2 × S2 => Gm p.1 p.2)
  (hGg : ContMDiff (𝐈.prod 𝐈) 𝐈 ∞ fun p : S2 × S2 => Gg p.1 p.2)
  {g : S2 → S2} (hgm : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ w, Gm y w = g w)
  (hgg : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ w, Gg y w = g w)

include hGm hGg hgm hgg in
lemma p1kj_near : P1heNear (Q := ℝ) g (fun _ => Gm) (fun _ => Gg) univ where
  g_smooth := by
    have h : g = fun w => Gm (pt 2) w := funext fun w => (hgm.self_of_nhds w).symm
    rw [h]
    exact hGm.comp (contMDiff_const.prodMk contMDiff_id)
  isOpen := isOpen_univ
  main_smooth κ _ y w := (hGm (y, w)).comp (κ, y, w)
    (f := fun q : ℝ × S2 × S2 => q.2) contMDiffAt_snd
  ghost_smooth κ _ y w := (hGg (y, w)).comp (κ, y, w)
    (f := fun q : ℝ × S2 × S2 => q.2) contMDiffAt_snd
  near := by
    filter_upwards [hgm, hgg] with y a1 a2 _ _ w using ⟨a1 w, a2 w⟩

include hG hσ h1 hδ0 hδ hW hβ hGm hGg hgm hgg in
/-- **The lift near `a = 0`** for target maps depending on the point, with the translation `b`. -/
theorem p1kj_lift (hG1 : Gm (pt 1) (pt 1) = pt 1) {b : EU 0} (hb : b ∈ (EU).smooth) {r : ℝ}
    (hN : P1hkNeck hA δ h0 hmono hD r) {x₀ x₀' : EU 0} (hx₀ : ‖x₀ + b‖ < r) {r' : ℝ} (hr' : r' ≤ r)
    (hx₀' : ‖x₀'‖ < r') (hm : ∀ y, 𝐖 x₀' (Sum.inl y) = Gm y (𝐖 (x₀ + b) (Sum.inl y)))
    (hg : ∀ y, 𝐖 x₀' (Sum.inr y) = Gg y (𝐖 (x₀ + b) (Sum.inr y))) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ (V : Set (((ScBanach.const ℂ).prod EU) 0)) (X : ((ScBanach.const ℂ).prod EU) 0 → EU 0),
      IsOpen V ∧ ((0 : ℂ), x₀) ∈ V ∧ IsScSmooth V X ∧ X ((0 : ℂ), x₀) = x₀' ∧
      ∀ s ∈ V, ‖s.1‖ < s₀ ∧ ‖s.2 + b‖ < r ∧ ‖X s‖ < r' ∧
        P1kjRel β s.1 Gm Gg (𝐖 (s.2 + b)) (𝐖 (X s)) := by
  set S : ScBanach := (ScBanach.const ℂ).prod EU with hS
  set U : Set (S 0) := {s | ‖s.2 + b‖ < r} with hU
  have hUo : IsOpen U := isOpen_lt ((continuous_snd.add continuous_const).norm) continuous_const
  have hUd := p1nsi_isScDomain hUo
  have ha : IsScSmooth (F := ScBanach.const ℂ) U fun s : S 0 => s.1 :=
    (ScBanach.prodFstOp (ScBanach.const ℂ) EU).isScSmooth hUd
  have hx : IsScSmooth (F := EU) U fun s : S 0 => s.2 + b :=
    ((ScBanach.prodSndOp (ScBanach.const ℂ) EU).isScSmooth hUd).add hUd (p1kj_const hUo hb)
  have hP : IsScSmooth (F := ScBanach.const (ℂ × P1tcW)) U fun s : S 0 => (s.1, (0 : P1tcW)) :=
    p1cc_sm_comp (f := fun a : ℂ => (a, (0 : P1tcW))) (contDiff_id.prodMk contDiff_const) hUo ha
  have hl : IsScSmooth (F := ScBanach.const ℝ) U fun _ : S 0 => (0 : ℝ) :=
    p1cc_sm_comp (f := fun _ : ℂ => (0 : ℝ)) contDiff_const hUo ha
  have hB : ∀ a : ℂ, p1tcB (a, (0 : P1tcW)) = a := fun a => by
    change p1pm (Complex.exp (2 * Real.pi * (0 - 0))) a = a
    rw [sub_zero, mul_zero, Complex.exp_zero, p1pm_one]
  have d1 := fun a : ℂ => (p1he_dom_id a).1
  have d2 := fun a : ℂ => (p1he_dom_id a).2
  obtain ⟨V, hVo, h0V, hVU, X, hX, hX0, -, hV⟩ := p1he_lift_core hA hD hG h1 hA hD hG hσ h1 hδ0 hδ hW
    hβ (p1kj_near hGm hGg hgm hgg) (p1tc1_coef 0) hUo ha hx hP hl (fun s _ => hB s.1)
    (fun s _ => Iff.rfl) (s₀ := ((0 : ℂ), x₀)) hx₀ rfl (mem_univ _)
    (fun s _ => by
      change Gm (pt 1) (𝐖 (s.2 + b) (Sum.inl (p1Mob (p1ttCf p1tcK1 p1tcK2 p1tcDp (s.1, 0)) (pt 1)))) = _
      rw [d1, id, p1kjW_pt, hG1])
    (fun s hs => hN _ hs) (N₂ := {x | ‖x‖ < r'}) (isOpen_lt continuous_norm continuous_const)
    (fun x hx => (hN x (hx.trans_le hr')).imp fun _ k => k.1) hx₀'
    (fun y => by
      change _ = Gm y (𝐖 (x₀ + b) (Sum.inl (p1Mob (p1ttCf p1tcK1 p1tcK2 p1tcDp (0, 0)) y)))
      rw [d1]; exact hm y)
    (fun y => by
      change _ = Gg y (𝐖 (x₀ + b) (Sum.inr (p1Mob (p1ttCg p1tcK1 p1tcK2 p1tcDm (0, 0)) y)))
      rw [d2]; exact hg y) hs₀
  refine ⟨V, X, hVo, h0V, hX, hX0, fun s hs => ?_⟩
  obtain ⟨⟨b1, -⟩, b2, -, -, b5, b6⟩ := hV s hs
  refine ⟨b2, hVU hs, b1, fun e y => ?_, fun e y => ?_⟩
  · have h := b5 e y
    simp only [d1, d2, id] at h
    exact h
  · obtain ⟨c1, c2, -⟩ := b6 e
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · have h := c1 y hy
      simp only [d1, id] at h
      exact h
    · have h := c2 y hy
      simp only [d1, id] at h
      exact h

set_option maxHeartbeats 1000000 in
-- the smallness conditions of the lift and of its projection are collected
include hG hσ h1 hδ0 hδ hW hβ hGm hGg hgm hgg in
/-- **The lift with values in the splicing core**: `(a, x) ↦ (a, π_a(X(a, x) - b'))`, where `b'` is
a smooth point, with `W_{x + b}` and `W_{X'(a, x) + b'}` related by `Gm`, `Gg` over `a`. -/
theorem p1kj_lift_core (hG1 : Gm (pt 1) (pt 1) = pt 1) {b b' : EU 0} (hb : b ∈ (EU).smooth)
    (hb' : b' ∈ (EU).smooth) {r : ℝ} (hN : P1hkNeck hA δ h0 hmono hD r) {x₀ x₀' : EU 0}
    (hx₀ : ‖x₀ + b‖ < r) {r' : ℝ} (hx₀' : ‖x₀'‖ < r') (hbr : ‖x₀' + b'‖ < r)
    (hm : ∀ y, 𝐖 (x₀' + b') (Sum.inl y) = Gm y (𝐖 (x₀ + b) (Sum.inl y)))
    (hg : ∀ y, 𝐖 (x₀' + b') (Sum.inr y) = Gg y (𝐖 (x₀ + b) (Sum.inr y))) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ (V : Set (((ScBanach.const ℂ).prod EU) 0)) (X : ((ScBanach.const ℂ).prod EU) 0 → EU 0),
      IsOpen V ∧ ((0 : ℂ), x₀) ∈ V ∧
      IsScSmooth V (scPair (fun s : ((ScBanach.const ℂ).prod EU) 0 => s.1) X) ∧
      X ((0 : ℂ), x₀) = x₀' ∧
      ∀ s ∈ V, ‖s.1‖ < s₀ ∧ ‖s.1‖ < saA1 hG ∧ ‖X s‖ < r' ∧ π𝐬 s.1 (X s) = X s ∧ ‖X s + b'‖ < r ∧
        ‖s.2 + b‖ < r ∧ ‖π𝐬 s.1 (s.2 + b)‖ < r ∧ ‖π𝐬 s.1 (X s + b')‖ < r ∧
        P1kjRel β s.1 Gm Gg (𝐖 (s.2 + b)) (𝐖 (X s + b')) := by
  set S : ScBanach := (ScBanach.const ℂ).prod EU with hS
  obtain ⟨V, X, hVo, h0V, hX, hX0, hV⟩ := p1kj_lift hA δ h0 hmono hD hG hσ h1 hδ0 hδ hW hβ hGm hGg hgm
    hgg hG1 hb hN hx₀ le_rfl hbr hm hg (lt_min hs₀ (saA1_pos hG))
  have hVd := p1nsi_isScDomain hVo
  have ha : IsScSmooth (F := ScBanach.const ℂ) V fun s : S 0 => s.1 :=
    (ScBanach.prodFstOp (ScBanach.const ℂ) EU).isScSmooth hVd
  have hX1 : IsScSmooth (F := EU) V fun s : S 0 => X s - b' := hX.sub hVd (p1kj_const hVo hb')
  have hVs : ∀ s ∈ V, ‖s.1‖ < saA1 hG := fun s hs => (hV s hs).1.trans_le (min_le_right _ _)
  have hY : IsScSmooth (F := EU) V fun s : S 0 => π𝐬 s.1 (X s - b') :=
    p1kj_proj_smooth hA δ h0 hmono hD hG hσ hδ0 hβ hVo hX1 hVs
  set Y : S 0 → EU 0 := fun s => π𝐬 s.1 (X s - b') with hYd
  have hY0 : Y ((0 : ℂ), x₀) = x₀' := by
    change π𝐬 0 (X ((0 : ℂ), x₀) - b') = x₀'
    rw [p1NProj_zero, hX0, add_sub_cancel_right]
  have hZ : IsScSmooth (F := EU) V fun s : S 0 => π𝐬 s.1 (X s) :=
    p1kj_proj_smooth hA δ h0 hmono hD hG hσ hδ0 hβ hVo hX hVs
  have cY : ContinuousOn Y V := hY.isSc1.isSc0.continuousOn_base
  have cZ : ContinuousOn (fun s : S 0 => π𝐬 s.1 (X s)) V := hZ.isSc1.isSc0.continuousOn_base
  have hx : IsScSmooth (F := EU) V fun s : S 0 => s.2 + b :=
    ((ScBanach.prodSndOp (ScBanach.const ℂ) EU).isScSmooth hVd).add hVd (p1kj_const hVo hb)
  have cB : ContinuousOn (fun s : S 0 => π𝐬 s.1 (s.2 + b)) V :=
    (p1kj_proj_smooth hA δ h0 hmono hD hG hσ hδ0 hβ hVo hx hVs).isSc1.isSc0.continuousOn_base
  set V' : Set (S 0) := (V ∩ Y ⁻¹' {x | ‖x‖ < r' ∧ ‖x + b'‖ < r}) ∩
    ((V ∩ (fun s : S 0 => π𝐬 s.1 (X s)) ⁻¹' {x | ‖x‖ < r}) ∩
      (V ∩ (fun s : S 0 => π𝐬 s.1 (s.2 + b)) ⁻¹' {x | ‖x‖ < r})) with hV'
  have o1 : IsOpen {x : EU 0 | ‖x‖ < r' ∧ ‖x + b'‖ < r} :=
    (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt (continuous_id.add continuous_const).norm continuous_const)
  have hV'o : IsOpen V' := (cY.isOpen_inter_preimage hVo o1).inter
    ((cZ.isOpen_inter_preimage hVo (isOpen_lt continuous_norm continuous_const)).inter
      (cB.isOpen_inter_preimage hVo (isOpen_lt continuous_norm continuous_const)))
  have h0V' : ((0 : ℂ), x₀) ∈ V' := by
    refine ⟨⟨h0V, ?_⟩, ⟨h0V, ?_⟩, h0V, ?_⟩
    · change ‖Y _‖ < r' ∧ ‖Y _ + b'‖ < r
      rw [hY0]; exact ⟨hx₀', hbr⟩
    · change ‖π𝐬 0 (X ((0 : ℂ), x₀))‖ < r
      rw [p1NProj_zero, hX0]; exact hbr
    · change ‖π𝐬 0 (x₀ + b)‖ < r
      rw [p1NProj_zero]; exact hx₀
  have hV'd := p1nsi_isScDomain hV'o
  have hsub : V' ⊆ V := fun s hs => hs.1.1
  refine ⟨V', Y, hV'o, h0V', (ha.of_subset hV'd hsub).scPair hV'd (hY.of_subset hV'd hsub), hY0,
    fun s hs => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := hV s (hsub hs)
  have a5 := a1.trans_le (min_le_right _ _)
  have hid : ∀ v, π𝐬 s.1 (π𝐬 s.1 v) = π𝐬 s.1 v := fun v =>
    congrArg (fun T : EU 0 →L[ℝ] EU 0 => T v) (p1NProj_idem hA δ h0 hmono hD hG hσ hβ a5)
  have hpe : π𝐬 s.1 (Y s + b') = π𝐬 s.1 (X s) := by
    rw [map_add, hYd]; simp only []
    rw [hid, ← map_add, sub_add_cancel]
  refine ⟨a1.trans_le (min_le_left _ _), a5, hs.1.2.1, hid _, hs.1.2.2, a2, hs.2.2.2,
    by rw [hpe]; exact hs.2.1.2, ?_⟩
  have q1 := p1kj_same_proj hA δ h0 hmono hD hG hσ h1 hβ hN a5 a3 hs.2.1.2
  have q2 := p1kj_same_proj hA δ h0 hmono hD hG hσ h1 hβ hN a5 (x := Y s + b') hs.1.2.2
    (by rw [hpe]; exact hs.2.1.2)
  rw [hpe] at q2
  exact a4.congr ⟨fun _ => rfl, fun _ => rfl⟩ (q1.symm.trans q2)

end Lift

end Two

end GWMemoir
