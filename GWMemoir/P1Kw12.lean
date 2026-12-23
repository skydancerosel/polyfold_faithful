import GWMemoir.P1Kw11
import GWMemoir.P1Hf1

/-!
# The relation of the forms over a nodal centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and §4.4.

`y₀` is a point of the chart of `W` with the smooth map `W_{y₀}`, `u = M_T W_{y₀}` the centre of the
memoir's chart, and `x₁`, `x₂` are the sections with `⊕_a u = M_T ⊕_a W_{x₁}` and
`⊕_a exp_u(η) = M_T ⊕_a W_{x₂}`.

* `P1kwSt`: the height `S` and the coefficients `f`, `f'` near the node; **`p1kw_exists_st`**;
* `P1kwGp`: the conditions on `(a, x₁, x₂)`; **`p1kw_gp`**: they hold near `(0, y₀, y₀)`;
* `P1kwGam`: the form `Γ(⊕_a u, ⊕_a exp_u(η)) Ξ`; **`P1kwSt.rel_direct`**, **`P1kwSt.rel_reverse`**:
  the relations `GWMemoir.P1kwRel` between the forms of the two bundles, in both directions.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open GWMemoir.Neck (glLength glTwist stdCutoff isCutoff_stdCutoff eventually_le_glLength)

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. Two uniform statements -/

/-- **Near points stay in the domain of `Γ`** after the transformations `M_{κ(z)}`. -/
lemma p1kw_unif (X : P1kwG) {κ : S2 → p1Conf3} (hκ : Continuous κ) :
    ∃ ε > 0, ∀ z p q : S2, dist p q < ε → (p1Mob (κ z) p, p1Mob (κ z) q) ∈ X.D := by
  have h : Continuous (fun q : p1Conf3 × S2 => p1Mob q.1 q.2) :=
    ContMDiff.continuous (I := p1I3.prod 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, E2)) (n := ∞) contMDiff_p1Mob
  have h1 : Continuous fun r : S2 × S2 × S2 => (κ r.1, r.2.1) :=
    (hκ.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)
  have h2 : Continuous fun r : S2 × S2 × S2 => (κ r.1, r.2.2) :=
    (hκ.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd)
  have h3 : Continuous fun r : S2 × S2 × S2 => p1Mob (κ r.1) r.2.1 := by
    simpa only [Function.comp_def] using h.comp h1
  have h4 : Continuous fun r : S2 × S2 × S2 => p1Mob (κ r.1) r.2.2 := by
    simpa only [Function.comp_def] using h.comp h2
  have hm : Continuous fun r : S2 × S2 × S2 => (p1Mob (κ r.1) r.2.1, p1Mob (κ r.1) r.2.2) :=
    h3.prodMk h4
  set K : Set (S2 × S2 × S2) := {r | (p1Mob (κ r.1) r.2.1, p1Mob (κ r.1) r.2.2) ∉ X.D} with hK
  have hKc : IsCompact K := (X.D_isOpen.preimage hm).isClosed_compl.isCompact
  rcases K.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun z p q _ => ?_⟩
    by_contra h
    have : (z, p, q) ∈ K := h
    rw [he] at this; exact this
  · have hd : Continuous fun r : S2 × S2 × S2 => dist r.2.1 r.2.2 :=
      (continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd)
    obtain ⟨r₀, hr₀, hmin⟩ := hKc.exists_isMinOn hne hd.continuousOn
    refine ⟨dist r₀.2.1 r₀.2.2, dist_pos.2 fun e => hr₀ ?_, fun z p q h => ?_⟩
    · rw [e]; exact X.D_diag _
    · by_contra hh
      exact absurd (hmin (show (z, p, q) ∈ K from hh)) (not_le.2 h)

/-- **The twist of the glued sphere on the two sides of the neck.** -/
lemma p1kw_hfC {T : P1hdTw twoSpheres} {ψ : OpenPartialHomeomorph S2 E2} {S : ℝ} {c₀ : p1Conf3}
    {r : ℝ} {u : twoSpheres.S → S2} (H : P1kwNb T ψ S c₀ r u) {ρ : ℝ} (hA : P1hfFlat T ρ) {a : ℂ}
    (ha : a ∈ t4kΛ) (hR : 2 * S + 8 ≤ glLength a)
    (h : Real.exp (-Real.pi * glLength a) ≤ ρ) :
    (∀ y ∈ p1bxWp a, p1hfC T a y = T.c (Sum.inl y)) ∧
      ∀ w ∈ p1bxWm a, p1hfC T a (t4kI a w) = T.c (Sum.inr w) := by
  have hβ := isCutoff_stdCutoff
  have one : ∀ y, zyB a y = 1 → p1hfC T a y = T.c (Sum.inl y) := fun y h1 => by
    obtain ⟨z1, z2⟩ := p1he_side_disc hβ h (p1hn8_side.2 h1)
    exact p1hfC_main hA h (by
      have := p1he_inv_far (a := a) z1 z2
      rwa [p1he_inv_inv] at this)
  have ne : ∀ y, zyB a y ≠ 1 → p1hfC T a y = T.c (Sum.inr (t4kI a y)) := fun y h1 => by
    obtain ⟨y1, y2⟩ := p1he_not_side_disc hβ h fun k => h1 (p1hn8_side.1 k)
    rw [p1hfC_ghost hA y1 y2, p1he_theta, p1kw_I_eq ha]
  refine ⟨fun y hy => ?_, fun w hw => ?_⟩
  · by_cases h1 : zyB a y = 1
    · exact one y h1
    · obtain ⟨p, -, -, -, l3, l4, -⟩ := H.mid ha hR (hy.resolve_left ha.1) h1
      rw [ne y h1, (H.tw _ l4).2, (H.tw _ l3).1]
  · rw [ne _ (hw.resolve_left ha.1), t4kI_invol ha]

/-! ## 2. The data over a nodal centre -/

section St

variable (C : NTChart sphTree2 ntCentre2)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (X : P1kwG) (T : P1hdTw twoSpheres)
  (ψ : OpenPartialHomeomorph S2 E2) (y₀ : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0)

local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
local notation "ηA" => p1NEta hA C.δ C.h0 C.hmono hD

/-- The centre `u = M_T W_{y₀}`. -/
def p1kwU (z : twoSpheres.S) : S2 := p1Mob (T.c z) (p1bxPre (ηA y₀) z)

/-- The factor `N` at the nodal value. -/
def p1kwN0 : E2 → E2 →L[ℝ] E2 :=
  p1kwNn ψ (T.c (Sum.inl (pt 2))) (φp (p1bxPre (ηA y₀) (Sum.inl (pt 2))))

local notation "c₀" => T.c (Sum.inl (pt 2 : S2))
local notation "v₀" => φp (p1bxPre (ηA y₀) (Sum.inl (pt 2)))
local notation "𝐍" => p1kwN0 C hA hD T ψ y₀
local notation "𝐮" => p1kwU C hA hD T y₀

/-- **The values near the node**: the glued map `⊕_a W_x` takes values within `ε` of the nodal value
at height above `S`, in the chart at `e₂`. -/
structure P1kwRg (S ε : ℝ) (a : ℂ) (x : (EA) 0) : Prop where
  P : ∀ y ∈ p1bxWp a, p1nnHs S < p1nsHt y → p1bucPm a (p1bxPre (ηA x)) y ∈ (φp).source ∧
    ‖φp (p1bucPm a (p1bxPre (ηA x)) y) - v₀‖ < ε
  M : ∀ w ∈ p1bxWm a, p1nnHs S < p1nsHt w → p1bucMm a (p1bxPre (ηA x)) w ∈ (φp).source ∧
    ‖φp (p1bucMm a (p1bxPre (ηA x)) w) - v₀‖ < ε

/-- **The height and the coefficients near the node.** -/
structure P1kwSt (S ε : ℝ) (f f' : E2 × E2 × ℝ → E2 →L[ℝ] E2) : Prop where
  two : 2 ≤ S
  pos : 0 < ε
  nb : ∃ r, P1kwNb T ψ S c₀ r 𝐮
  disc : P1bx9Disc (p1bvA0 C) S
  smooth : ContDiff ℝ ∞ f
  smooth' : ContDiff ℝ ∞ f'
  eq : ∀ x₁ x₂ : E2, ‖x₁ - v₀‖ < ε → ‖x₂ - v₀‖ < ε → ∀ ρ ∈ Icc (0 : ℝ) 1,
    f (x₁, x₂, ρ) = p1kwA X.fw c₀ (x₁, x₂) * p1kwAr 𝐍 ρ x₁
  eq' : ∀ x₁ x₂ : E2, ‖x₁ - v₀‖ < ε → ‖x₂ - v₀‖ < ε → ∀ ρ ∈ Icc (0 : ℝ) 1,
    IsUnit (p1kwAr 𝐍 ρ x₂) ∧
    f' (x₁, x₂, ρ) = Ring.inverse (p1kwAr 𝐍 ρ x₂) * p1kwA X.inv c₀ (x₁, x₂)
  near : ∃ ρ > 0, ∀ᶠ x in 𝓝 y₀, P1bxSmN C.δ C.h0 C.hmono hA hD x → ∀ a : ℂ, ‖a‖ < ρ →
    P1kwRg C hA hD y₀ S ε a x

variable (hs1 : ∀ j, A.s0 j = 1) (hψ : ψ ∈ IsManifold.maximalAtlas 𝐈 ∞ S2)
  (hy₀ : ContMDiff 𝐈 𝐈 ∞
    (p1bxPre (p1NEta hA C.δ C.h0 C.hmono hD y₀) : twoSpheres.S → S2))
  (hs : p1kwU C hA hD T y₀ (Sum.inl (pt 2)) ∈ ψ.source ∧
    ψ (p1kwU C hA hD T y₀ (Sum.inl (pt 2))) = 0)

lemma p1kwU_smooth (hy₀ : ContMDiff 𝐈 𝐈 ∞ (p1bxPre (ηA y₀) : twoSpheres.S → S2)) :
    ContMDiff 𝐈 𝐈 ∞ 𝐮 := fun z =>
  ContMDiffAt.comp (g := fun q : p1Conf3 × S2 => p1Mob q.1 q.2)
    (f := fun z => (T.c z, p1bxPre (ηA y₀) z)) z (contMDiff_p1Mob _)
    ((T.smooth z).prodMk (hy₀ z))

include hs1 hψ hy₀ hs in
/-- **Existence.** -/
theorem p1kw_exists_st : ∃ S ε f f', P1kwSt C hA hD X T ψ y₀ S ε f f' := by
  have hn : p1bxPre (ηA y₀) (Sum.inl (pt 2)) = p1bxPre (ηA y₀) (Sum.inr (pt 2)) :=
    p1kjW_node hA C.δ C.h0 C.hmono hD y₀
  have hq₀ : p1bxPre (ηA y₀) (Sum.inl (pt 2)) ∈ (φp).source := by
    rw [hn]; exact p1bxPre_inr_source _ _
  have hus := (p1kwU_smooth C hA hD T y₀ hy₀).continuous
  have hT : T.c (Sum.inr (pt 2)) = c₀ := by
    obtain ⟨d, hd⟩ := T.const _ (mem_singleton _)
    exact ((hd (Sum.inr (pt 2)) (Sym2.mem_mk_right _ _)).self_of_nhds).trans
      ((hd (Sum.inl (pt 2)) (Sym2.mem_mk_left _ _)).self_of_nhds).symm
  obtain ⟨-, r, hr, S₁, hS₁, H₁⟩ := p1kw_exists_Nb T hψ (u := 𝐮) (hus.comp continuous_inl)
    (hus.comp continuous_inr) (by
      change p1Mob _ _ = p1Mob _ _
      rw [hT, hn]) hs
  obtain ⟨f, hf, ε₁, hε₁, F₁⟩ := p1kw_exists_f X.fw hψ hq₀ hs.1 (X.D_diag _)
  obtain ⟨f', hf', ε₂, hε₂, F₂⟩ := p1kw_exists_f' X.inv hψ hq₀ hs.1 (X.D_diag _)
  set ε := min ε₁ ε₂ with hε
  obtain ⟨S₂, hS₂, H₂⟩ := p1kw_near hA hD hs1 y₀ (O := {v | ‖v - v₀‖ < ε})
    (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const) (by
      change ‖_ - _‖ < ε
      rw [hn, sub_self, norm_zero]; exact lt_min hε₁ hε₂)
  obtain ⟨S, hS, hd⟩ := p1bx9_exists_S (p1bvA0 C) (p1bvA0_glue C) (max 2 (max S₁ S₂))
  have hS1 : S₁ ≤ S := ((le_max_left _ _).trans (le_max_right _ _)).trans hS
  have hS2 : S₂ ≤ S := ((le_max_right _ _).trans (le_max_right _ _)).trans hS
  obtain ⟨ρ, hρ, H₃⟩ := H₂ S hS2
  refine ⟨S, ε, f, f', (le_max_left _ _).trans hS, lt_min hε₁ hε₂, ⟨r, H₁ S hS1⟩, hd, hf, hf',
    fun x₁ x₂ h1 h2 ρ hρ => (F₁ x₁ x₂ (h1.trans_le (min_le_left _ _))
      (h2.trans_le (min_le_left _ _)) ρ hρ).2,
    fun x₁ x₂ h1 h2 ρ hρ => F₂ x₁ x₂ (h1.trans_le (min_le_right _ _))
      (h2.trans_le (min_le_right _ _)) ρ hρ, ρ, hρ, ?_⟩
  filter_upwards [H₃] with x hx hN a ha
  exact ⟨(hx hN a ha).1, (hx hN a ha).2⟩

/-- **The conditions on `(a, x₁, x₂)`.** -/
structure P1kwGp (S ε : ℝ) (a : ℂ) (x₁ x₂ : (EA) 0) : Prop where
  half : ‖a‖ < 1 / 2
  len : a ≠ 0 → 2 * S + 8 ≤ glLength a
  low : ∀ z, p1bxTh S z ≠ 1 → a = 0 ∨ zyB a z = 1
  low' : ∀ w, p1bxTh S w ≠ 1 → a = 0 ∨ zyB a (t4kI a w) = 0
  rg₁ : P1kwRg C hA hD y₀ S ε a x₁
  rg₂ : P1kwRg C hA hD y₀ S ε a x₂
  dP : ∀ z ∈ p1bxWp a, (p1Mob (T.c (Sum.inl z)) (p1bucPm a (p1bxPre (ηA x₁)) z),
    p1Mob (T.c (Sum.inl z)) (p1bucPm a (p1bxPre (ηA x₂)) z)) ∈ X.D
  dM : ∀ w ∈ p1bxWm a, (p1Mob (T.c (Sum.inr w)) (p1bucMm a (p1bxPre (ηA x₁)) w),
    p1Mob (T.c (Sum.inr w)) (p1bucMm a (p1bxPre (ηA x₂)) w)) ∈ X.D
  farP : ∀ z, a = 0 ∨ zyB a z = 1 → p1bxPre (ηA x₁) (Sum.inl z) = p1bxPre (ηA y₀) (Sum.inl z)
  farM : ∀ w, a = 0 ∨ zyB a (t4kI a w) = 0 →
    p1bxPre (ηA x₁) (Sum.inr w) = p1bxPre (ηA y₀) (Sum.inr w)
  glP : a ≠ 0 → ∀ y ∈ p1bxWp a, p1kjGl ψ stdCutoff a 𝐮 y =
    p1Mob (T.c (Sum.inl y)) (p1bucPm a (p1bxPre (ηA x₁)) y)
  glM : a ≠ 0 → ∀ w ∈ p1bxWm a, p1kjGl ψ stdCutoff a 𝐮 (t4kI a w) =
    p1Mob (T.c (Sum.inr w)) (p1bucMm a (p1bxPre (ηA x₁)) w)
  tP : a ≠ 0 → ∀ y ∈ p1bxWp a, p1hfC T a y = T.c (Sum.inl y)
  tM : a ≠ 0 → ∀ w ∈ p1bxWm a, p1hfC T a (t4kI a w) = T.c (Sum.inr w)

/-- `x₁` gives the glued centre: `M_T ⊕_a W_{x₁} = ⊕_a u`. -/
def P1kwCx (a : ℂ) (x₁ : (EA) 0) : Prop :=
  (a = 0 → ∀ z, p1Mob (T.c z) (p1bxPre (ηA x₁) z) = 𝐮 z) ∧
  (a ≠ 0 → ∀ y, p1Mob (p1hfC T a y) (p1NGl stdCutoff a (p1bxPre (ηA x₁)) y) =
    p1kjGl ψ stdCutoff a 𝐮 y)

variable {C hA hD X T ψ y₀} {S ε : ℝ} {f f' : E2 × E2 × ℝ → E2 →L[ℝ] E2}
  (H : P1kwSt C hA hD X T ψ y₀ S ε f f') (hG : GlueCharts A)

include H hs1 hG hy₀ in
/-- **The conditions hold near `(0, y₀, y₀)`.** -/
theorem p1kw_gp : ∃ ρ > 0, ∃ U ∈ 𝓝 y₀, ∀ x ∈ U, P1bxSmN C.δ C.h0 C.hmono hA hD x →
    ∀ x' ∈ U, P1bxSmN C.δ C.h0 C.hmono hA hD x' → ∀ a : ℂ, ‖a‖ < ρ →
      P1kwCx C hA hD T ψ y₀ a x → P1kwGp C hA hD X T ψ y₀ S ε a x x' := by
  obtain ⟨ρ₁, hρ₁, H₁⟩ := H.near
  obtain ⟨e₁, he₁, D₁⟩ := p1kw_unif X (p1hf_smooth_inl T).continuous
  obtain ⟨e₂, he₂, D₂⟩ := p1kw_unif X (p1hf_smooth_inr T).continuous
  have he : 0 < min e₁ e₂ / 2 := by have := lt_min he₁ he₂; linarith
  obtain ⟨ρ₂, hρ₂, H₂⟩ := p1kw_close hA hD hs1 hG C.hδ y₀ hy₀ he
  obtain ⟨ρ₃, hρ₃, H₃⟩ := p1bx17_small_b (S + 1)
  obtain ⟨ρ₄, hρ₄, H₄⟩ := Metric.eventually_nhds_iff.1 (eventually_le_glLength (2 * S + 8))
  obtain ⟨ρf, hfl⟩ := p1hf_exists_flat T
  obtain ⟨ρ₅, hρ₅, H₅⟩ : ∃ ρ > 0, ∀ a : ℂ, a ≠ 0 → ‖a‖ < ρ →
      Real.exp (-Real.pi * glLength a) ≤ ρf := by
    obtain ⟨n, hn⟩ := exists_nat_gt (-Real.log ρf)
    obtain ⟨ρ, hρ, K⟩ := Metric.eventually_nhds_iff.1 (eventually_le_glLength n)
    refine ⟨ρ, hρ, fun a h ha => ?_⟩
    have k := K (by rw [dist_zero_right]; exact ha) h
    rw [← Real.le_log_iff_exp_le hfl.pos]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [Real.pi_gt_three]
  obtain ⟨r, hnb⟩ := H.nb
  refine ⟨min (min (min ρ₁ ρ₂) (min ρ₃ ρ₄)) (min ρ₅ (1 / 2)), by positivity,
    _, H₁.and H₂, fun x ⟨h1, h2⟩ hN x' ⟨h1', h2'⟩ hN' a ha hx => ?_⟩
  have a1 : ‖a‖ < ρ₁ := ha.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans
    (min_le_left _ _))
  have a2 : ‖a‖ < ρ₂ := ha.trans_le (((min_le_left _ _).trans (min_le_left _ _)).trans
    (min_le_right _ _))
  have a3 : ‖a‖ < ρ₃ := ha.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans
    (min_le_left _ _))
  have a4 : ‖a‖ < ρ₄ := ha.trans_le (((min_le_left _ _).trans (min_le_right _ _)).trans
    (min_le_right _ _))
  have a5 : ‖a‖ < ρ₅ := ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have a6 : ‖a‖ < 1 / 2 := ha.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hlen : a ≠ 0 → 2 * S + 8 ≤ glLength a := fun h => H₄ (by rwa [dist_zero_right]) h
  have hlow : ∀ z, p1bxTh S z ≠ 1 → p1nsHt z ≤ p1nnHs (S + 1) := fun z hz => by
    by_contra hh
    exact hz (p1bxTh_one (not_le.1 hh).le)
  have tri : ∀ {p q w : S2}, dist p w < min e₁ e₂ / 2 → dist q w < min e₁ e₂ / 2 →
      dist p q < min e₁ e₂ := fun {p q w} h h' => by
    have := dist_triangle p w q
    rw [dist_comm w q] at this
    linarith
  have glP : a ≠ 0 → ∀ y ∈ p1bxWp a, p1kjGl ψ stdCutoff a 𝐮 y =
      p1Mob (T.c (Sum.inl y)) (p1bucPm a (p1bxPre (ηA x)) y) := fun h y hy => by
    rw [← hx.2 h y, (p1kw_hfC hnb hfl ⟨h, a6⟩ (hlen h) (H₅ a h a5)).1 y hy, p1buc6_Pm1 h]
  have glM : a ≠ 0 → ∀ w ∈ p1bxWm a, p1kjGl ψ stdCutoff a 𝐮 (t4kI a w) =
      p1Mob (T.c (Sum.inr w)) (p1bucMm a (p1bxPre (ηA x)) w) := fun h w hw => by
    rw [← hx.2 h _, (p1kw_hfC hnb hfl ⟨h, a6⟩ (hlen h) (H₅ a h a5)).2 w hw, p1buc6_Mm1 h]
  refine {
    half := a6
    len := hlen
    low := fun z hz => or_iff_not_imp_left.2 fun h => (H₃ a ⟨h, a6⟩ a3).1 z (hlow z hz)
    low' := fun w hw => or_iff_not_imp_left.2 fun h => (H₃ a ⟨h, a6⟩ a3).2 w (hlow w hw)
    rg₁ := h1 hN a a1
    rg₂ := h1' hN' a a1
    dP := fun z hz => D₁ z _ _ ((tri ((h2 hN a a2).1 z hz) ((h2' hN' a a2).1 z hz)).trans_le
      (min_le_left _ _))
    dM := fun z hz => D₂ z _ _ ((tri ((h2 hN a a2).2 z hz) ((h2' hN' a a2).2 z hz)).trans_le
      (min_le_right _ _))
    farP := fun z hz => ?_
    farM := fun w hw => ?_
    glP := glP
    glM := glM
    tP := fun h => (p1kw_hfC hnb hfl ⟨h, a6⟩ (hlen h) (H₅ a h a5)).1
    tM := fun h => (p1kw_hfC hnb hfl ⟨h, a6⟩ (hlen h) (H₅ a h a5)).2 }
  · by_cases h : a = 0
    · exact p1kw_mob_inj _ (hx.1 h (Sum.inl z))
    · have h1 := hz.resolve_left h
      have e := glP h z (Or.inr (by rw [h1]; exact one_ne_zero))
      rw [p1kwGl_one h1, p1buc6_mfar hz] at e
      exact (p1kw_mob_inj _ e).symm
  · by_cases h : a = 0
    · exact p1kw_mob_inj _ (hx.1 h (Sum.inr w))
    · have h1 := hw.resolve_left h
      have e := glM h w (Or.inr (by rw [h1]; exact zero_ne_one))
      rw [p1kwGl_zero ⟨h, a6⟩ h1, t4kI_invol ⟨h, a6⟩,
        p1buc6_mfar' a6 (p1bxPre_inr_source _ w) hw] at e
      exact (p1kw_mob_inj _ e).symm

end St

end GWMemoir
