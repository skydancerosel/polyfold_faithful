import GWMemoir.P1BunX16

/-!
# The far part and the neck part together: small parameters

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52), Theorem 2.57 (pp. 57–58) and Theorem 5.1 (pp. 135–147).

* `p1bx17_small_b`: for `|b|` small `β_b = 1` below a given height and `β_b ∘ I_b = 0` there;
* `p1bx17_maps`: near a diffeomorphism fixing `e₂` the heights below `H(S)` stay below `H(S')`;
* `P1bxTr`: a family of domain maps `(D, C)` with neck data, the relations with the lift `f` and the
  change `g` of the target;
* `P1bxTr.exists_reg`: the readings of `E^±` on the necks lie in a set where `g` is given in the
  chart at `e₂`;
* `P1bxTr.mix`: the relations `GWMemoir.P1bxMix`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. Small gluing parameters and compact families of maps -/

lemma p1bx17_cont : Continuous p1nsHt := contMDiff_p1nsHt.continuous

/-- Off `±e₂` a point is `σ(s, t)`. -/
lemma p1bx17_PS {z : S2} (hz : z ≠ pt 2) (hn : z ≠ -pt 2) : ∃ p : ℝ × ℝ, zyPS p = z := by
  have h0 : nodeU_chart z ≠ 0 := by
    intro h0
    refine hz ?_
    have h1 := nodeU_chart.left_inv ((nodeSa_mem_chi_source_iff z).2 hn)
    rw [h0] at h1
    rw [← h1, ← p1cd_chi_pt2]
    exact nodeU_chart.left_inv ((nodeSa_mem_chi_source_iff _).2 (pt_ne_neg 2))
  obtain ⟨p, hp, -⟩ := p1bz11_exists_PS hn h0
  exact ⟨p, hp⟩

lemma p1bx17_ht_PS (p : ℝ × ℝ) : p1nsHt (zyPS p) = p1nnHs p.1 := by rw [zyPS, p1nsHt_polar]

lemma p1bx17_le {s s' : ℝ} (h : p1nnHs s ≤ p1nnHs s') : s ≤ s' := by
  by_contra hc
  exact absurd h (not_le.2 (p1nnHs_strictMono (not_le.1 hc)))

/-- A point above all the heights `H(S)` is `e₂`. -/
lemma p1bx17_eq_pt2 {z : S2} (h : ∀ S : ℝ, p1nnHs S ≤ p1nsHt z) : z = pt 2 := by
  by_contra hz
  have hn : z ≠ -pt 2 := by
    rintro rfl
    have := h 1
    rw [p1nsHt_neg_two] at this
    linarith [p1bx11_Hs1]
  obtain ⟨p, rfl⟩ := p1bx17_PS hz hn
  have := p1bx17_le ((h (p.1 + 1)).trans_eq (p1bx17_ht_PS p))
  linarith

/-- **For `|b|` small, below the height `H(S)`: `β_b = 1` and `β_b ∘ I_b = 0`.** -/
theorem p1bx17_small_b (S : ℝ) : ∃ ε > 0, ∀ b ∈ t4kΛ, ‖b‖ < ε →
    (∀ z, p1nsHt z ≤ p1nnHs S → zyB b z = 1) ∧
    ∀ w, p1nsHt w ≤ p1nnHs S → zyB b (t4kI b w) = 0 := by
  obtain ⟨ε, hε, H⟩ := Metric.eventually_nhds_iff.1 (eventually_le_glLength (2 * |S| + 4))
  refine ⟨ε, hε, fun b hb hbε => ?_⟩
  have hR := H (by rwa [dist_zero_right]) hb.1
  have hS := le_abs_self S
  have hne : ∀ z : S2, p1nsHt z ≤ p1nnHs S → z ≠ pt 2 := fun z hz h => by
    rw [h, p1nsHt_pt2] at hz; exact absurd hz (not_le.2 (p1nnHs_lt_one S))
  constructor
  · intro z hz
    by_cases hn : z = -pt 2
    · rw [hn]; exact t4kG_neg _
    obtain ⟨p, rfl⟩ := p1bx17_PS (hne z hz) hn
    have hp : p.1 ≤ S := p1bx17_le ((p1bx17_ht_PS p).symm.trans_le hz)
    have e : zyPS p = zyPS ((p.1 - 1) + 1, p.2) := congrArg zyPS (Prod.ext (by
      change p.1 = p.1 - 1 + 1; ring) rfl)
    rw [e, zyB_PS]
    exact isCutoff_stdCutoff.one_of_le _ (by linarith)
  · intro w hw
    by_cases hn : w = -pt 2
    · rw [hn, zyI_neg hb]; exact t4kG_pt2 _
    obtain ⟨p, rfl⟩ := p1bx17_PS (hne w hw) hn
    have hp : p.1 ≤ S := p1bx17_le ((p1bx17_ht_PS p).symm.trans_le hw)
    have e : ((glLength b + 2 - p.1, glTwist b - p.2) : ℝ × ℝ) =
        ((glLength b + 1 - p.1) + 1, glTwist b - p.2) := Prod.ext (by
      change glLength b + 2 - p.1 = glLength b + 1 - p.1 + 1; ring) rfl
    rw [zyI_PS hb, e, zyB_PS]
    exact isCutoff_stdCutoff.zero_of_ge (by linarith)

/-- **Heights along a family of maps** near a diffeomorphism which fixes `e₂`. -/
theorem p1bx17_maps {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {Λ : Set P}
    (hΛ : IsOpen Λ) {Nf : P × S2 → S2}
    (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))
    {D : P → S2D} (hD : ∀ κ ∈ Λ, ∀ y, D κ y = Nf (κ, y)) {κ₀ : P} (h₀ : κ₀ ∈ Λ)
    (hfix : D κ₀ (pt 2) = pt 2) (S : ℝ) :
    ∃ S' : ℝ, S ≤ S' ∧ ∀ᶠ κ in 𝓝 κ₀, ∀ z, p1nsHt z ≤ p1nnHs S → p1nsHt (D κ z) ≤ p1nnHs S' := by
  have hKc : IsCompact {z : S2 | p1nsHt z ≤ p1nnHs S} :=
    (isClosed_le p1bx17_cont continuous_const).isCompact
  have hpt : ∀ z : S2, p1nsHt z ≤ p1nnHs S → ∃ T : ℝ, p1nsHt (D κ₀ z) < p1nnHs T := fun z hz => by
    by_contra hc
    push Not at hc
    have h1 := p1bx17_eq_pt2 hc
    have h2 : z = pt 2 := (D κ₀).injective (h1.trans hfix.symm)
    rw [h2, p1nsHt_pt2] at hz
    exact absurd hz (not_le.2 (p1nnHs_lt_one S))
  choose! T hT using hpt
  -- a finite cover
  obtain ⟨t, htc⟩ := hKc.elim_nhds_subcover'
    (fun z hz => {y | p1nsHt (D κ₀ y) < p1nnHs (T z)}) fun z hz =>
      (isOpen_lt (p1bx17_cont.comp (D κ₀).continuous) continuous_const).mem_nhds (hT z hz)
  obtain ⟨S', hS'⟩ := (t.image fun z => T z.1).exists_le
  refine ⟨max S S', le_max_left _ _, ?_⟩
  have key : ∀ z ∈ {z : S2 | p1nsHt z ≤ p1nnHs S}, ∀ᶠ p : P × S2 in 𝓝 (κ₀, z),
      p1nsHt (Nf p) ≤ p1nnHs (max S S') := fun z hz => by
    have h1 : p1nsHt (Nf (κ₀, z)) < p1nnHs (max S S') := by
      rw [← hD κ₀ h₀]
      obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 (htc hz)
      refine lt_of_lt_of_le hzi (p1nnHs_mono' ?_)
      exact (hS' _ (Finset.mem_image_of_mem _ hi)).trans (le_max_right _ _)
    exact (((p1bx17_cont.continuousAt).comp (hNf κ₀ h₀ z).continuousAt).eventually
      (gt_mem_nhds h1)).mono fun _ h => h.le
  have h2 := hKc.eventually_forall_of_forall_eventually (x₀ := κ₀)
    (P := fun (κ : P) (z : S2) => p1nsHt (Nf (κ, z)) ≤ p1nnHs (max S S')) key
  filter_upwards [h2, hΛ.mem_nhds h₀] with κ h3 h4 z hz
  rw [hD κ h4]
  exact h3 z hz

/-- `t4kI` commutes with the complex structure. -/
lemma p1bx17_I_holo (c : ℂ) (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI c) y).comp (jStdMap y) =
      (jStdMap (t4kI c y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (t4kI c) y) :=
  zr_t4kN_holo _ _ _ _ c y

lemma p1bx17_holo_trans {N₁ N₂ : S2D}
    (h1 : ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₁ y).comp (jStdMap y) =
      (jStdMap (N₁ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₁ y))
    (h2 : ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₂ y).comp (jStdMap y) =
      (jStdMap (N₂ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₂ y)) (y : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (N₁.trans N₂) y).comp (jStdMap y) =
      (jStdMap (N₁.trans N₂ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (N₁.trans N₂) y) := by
  have e : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (N₁.trans N₂) y =
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₂ (N₁ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₁ y) :=
    mfderiv_comp y (N₂.contMDiff.mdifferentiableAt (by simp))
      (N₁.contMDiff.mdifferentiableAt (by simp))
  rw [e]
  refine ContinuousLinearMap.ext fun v => ?_
  have a1 := congrArg (fun T : E2 →L[ℝ] E2 => T v) (h1 y)
  have a2 := congrArg (fun T : E2 →L[ℝ] E2 => T (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₁ y v)) (h2 (N₁ y))
  exact (congrArg (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N₂ (N₁ y)) a1).trans a2

/-! ## 2. The data -/

section Tr

variable (C : NTChart sphTree2 ntCentre2)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono)
  {P Pn : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Pn] [NormedSpace ℝ Pn] [FiniteDimensional ℝ Pn]

set_option hygiene false in
local notation "EU" => p1NEuSc hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "ηe" => p1NEta hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "QQ" => (parDom ℂ EU) 0

/-- **A family of domain maps `(D, C)` along a lift `f`** with neck data, for the change `g` of the
target. -/
structure P1bxTr (G : Set QQ) (f : QQ → QQ) (g : HolAutS2) (Λ : Set P) (Dm Cm : P → S2D)
    (Nd Nc : P × S2 → S2) (κf : QQ → P) (κn : QQ → Pn) (B : Set Pn) (N : ℕ) (h₁ : ℝ)
    (Ψp Ψm : Pn × (ℝ × ℝ) → ℝ × ℝ) : Prop where
  isOpen : IsOpen G
  smooth : IsScSmooth (E := parDom ℂ EU) (F := parDom ℂ EU) G f
  neck : P1bxNeck G κn (fun q : QQ => q.1) (fun q => (f q).1) (fun q => Dm (κf q))
    (fun q => Cm (κf q)) B N h₁ Ψp Ψm
  κn_smooth : IsScSmooth (E := parDom ℂ EU) (F := ScBanach.const Pn) G κn
  κf_smooth : IsScSmooth (E := parDom ℂ EU) (F := ScBanach.const P) G κf
  Λ_open : IsOpen Λ
  maps : MapsTo κf G Λ
  Nd_smooth : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nd (κ, y)
  Nc_smooth : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nc (κ, y)
  Nd_eq : ∀ κ ∈ Λ, ∀ y, Dm κ y = Nd (κ, y)
  Nc_eq : ∀ κ ∈ Λ, ∀ y, Cm κ y = Nc (κ, y)
  holD : ∀ κ ∈ Λ, ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Dm κ) y).comp (jStdMap y) =
    (jStdMap (Dm κ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Dm κ) y)
  holC : ∀ κ ∈ Λ, ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Cm κ) y).comp (jStdMap y) =
    (jStdMap (Cm κ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Cm κ) y)
  relP : ∀ q ∈ G, ∀ z ∈ p1bxWp (f q).1,
    p1bxMP (f q).1 (ηe (f q).2) z = g.φ (p1bxMP q.1 (ηe q.2) (Dm (κf q) z))
  relM : ∀ q ∈ G, ∀ w ∈ p1bxWm (f q).1,
    p1bxMM (f q).1 (ηe (f q).2) w = g.φ (p1bxMM q.1 (ηe q.2) (Cm (κf q) w))
  conj : ∀ q ∈ G, q.1 ≠ 0 → ∀ w, Cm (κf q) w = t4kI q.1 (Dm (κf q) (t4kI (f q).1 w))

variable {C hA hD} {G : Set QQ} {f : QQ → QQ} {g : HolAutS2} {Λ : Set P} {Dm Cm : P → S2D}
  {Nd Nc : P × S2 → S2} {κf : QQ → P} {κn : QQ → Pn} {B : Set Pn} {N : ℕ} {h₁ : ℝ}
  {Ψp Ψm : Pn × (ℝ × ℝ) → ℝ × ℝ}
  (H : P1bxTr C hA hD G f g Λ Dm Cm Nd Nc κf κn B N h₁ Ψp Ψm)

include H

lemma P1bxTr.zero {q : QQ} (hq : q ∈ G) (h : q.1 = 0) : (f q).1 = 0 := (H.neck.zero_iff q hq).2 h

lemma p1bx17_tendsto (ε a t : ℝ) (hε : ε = 1) :
    Tendsto (fun s : ℝ => zyPS (ε * s + a, t)) atTop (𝓝 (pt 2 : S2)) := by
  subst hε
  have h1 : Tendsto (fun s : ℝ => expPolar (1 * s + a, t)) atTop (𝓝 (0 : ℂ)) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
    have e : ∀ s : ℝ, ‖expPolar (1 * s + a, t)‖ = Real.exp (-2 * Real.pi * (1 * s + a)) := fun s =>
      norm_expPolar _
    simp only [e]
    refine Real.tendsto_exp_atBot.comp ?_
    refine Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) ?_
    exact tendsto_atTop_add_const_right _ _ (tendsto_id.congr fun s => (one_mul s).symm)
  have h2 : ContinuousAt nodeU_chart.symm (0 : ℂ) := by
    have := (nodeU_chart.continuousAt_symm (x := (0 : ℂ)) (by
      rw [← p1cd_chi_pt2]
      exact nodeU_chart.map_source ((nodeSa_mem_chi_source_iff _).2 (pt_ne_neg 2))))
    exact this
  have h3 := h2.tendsto.comp h1
  have e : nodeU_chart.symm (0 : ℂ) = (pt 2 : S2) := by
    rw [← p1cd_chi_pt2]
    exact nodeU_chart.left_inv ((nodeSa_mem_chi_source_iff _).2 (pt_ne_neg 2))
  rw [e] at h3
  exact h3

/-- Over a map with a node `D` fixes `e₂`. -/
theorem P1bxTr.fixD {q : QQ} (hq : q ∈ G) (h : q.1 = 0) : Dm (κf q) (pt 2) = pt 2 := by
  refine p1bx17_eq_pt2 fun S => ?_
  have h1 := p1bx17_tendsto H 1 (h₁ + 1) 0 rfl
  have h2 : Tendsto (fun s : ℝ => p1nsHt (Dm (κf q) (zyPS (1 * s + (h₁ + 1), 0)))) atTop
      (𝓝 (p1nsHt (Dm (κf q) (pt 2)))) :=
    ((p1bx17_cont.comp (Dm (κf q)).continuous).tendsto _).comp h1
  refine ge_of_tendsto h2 ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (S + N)] with s hs hs'
  have e := H.neck.main q hq s 0 hs (Or.inl h)
  have e2 : ((1 * s + (h₁ + 1), 0) : ℝ × ℝ) = (s + h₁ + 1, 0) := Prod.ext (by
    change 1 * s + (h₁ + 1) = s + h₁ + 1; ring) rfl
  rw [e2]
  change p1nnHs S ≤ p1nsHt (Dm (κf q) _)
  rw [show Dm (κf q) (zyPS (s + h₁ + 1, 0)) = _ from e, p1bx17_ht_PS]
  refine p1nnHs_mono' ?_
  have := abs_le.1 (H.neck.dispP _ (H.neck.maps hq) (s, 0))
  change S ≤ (Ψp (κn q, (s, 0))).1 + 1
  linarith [this.1]

/-- Over a map with a node `C` fixes `e₂`. -/
theorem P1bxTr.fixC {q : QQ} (hq : q ∈ G) (h : q.1 = 0) : Cm (κf q) (pt 2) = pt 2 := by
  refine p1bx17_eq_pt2 fun S => ?_
  have h1 := p1bx17_tendsto H 1 (h₁ + 1) 0 rfl
  have h2 : Tendsto (fun s : ℝ => p1nsHt (Cm (κf q) (zyPS (1 * s + (h₁ + 1), 0)))) atTop
      (𝓝 (p1nsHt (Cm (κf q) (pt 2)))) :=
    ((p1bx17_cont.comp (Cm (κf q)).continuous).tendsto _).comp h1
  refine ge_of_tendsto h2 ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (S + N)] with s hs hs'
  have e := H.neck.ghost q hq (-s) 0 (by linarith) (Or.inl h)
  have e2 : ((1 * s + (h₁ + 1), 0) : ℝ × ℝ) = (h₁ - -s + 1, -0) := Prod.ext (by
    change 1 * s + (h₁ + 1) = h₁ - -s + 1; ring) (by change (0 : ℝ) = -0; simp)
  rw [e2]
  change p1nnHs S ≤ p1nsHt (Cm (κf q) _)
  rw [show Cm (κf q) (zyPS (h₁ - -s + 1, -0)) = _ from e, p1bx17_ht_PS]
  refine p1nnHs_mono' ?_
  have := abs_le.1 (H.neck.dispM _ (H.neck.maps hq) (-s, 0))
  change S ≤ 1 - (Ψm (κn q, (-s, 0))).1
  have h3 : (Ψm (κn q, (-s, 0))).1 - -s ≤ N := this.2
  linarith

/-- **The readings on the necks lie in a set where `g` is given in the chart at `e₂`.** -/
theorem P1bxTr.exists_reg (hs0 : ∀ j, 1 ≤ A.s0 j) {u₀ : QQ} (hu₀ : u₀ ∈ G) (h0 : u₀.1 = 0) :
    ∃ (O : Set E2) (Ge : E2 → E2) (S₀ : ℝ), P1bxTg g.φ O Ge ∧ 1 ≤ S₀ ∧ ∀ᶠ x in 𝓝 u₀.2,
      P1bxSmN C.δ C.h0 C.hmono hA hD x → ∀ a : ℂ, ‖a‖ < 1 / 2 → P1bxReg O S₀ a (ηe x) := by
  have h0' := H.zero hu₀ h0
  obtain ⟨hc₀, -, -, -⟩ := p1NEta_spec hA C.δ C.h0 C.hmono hD u₀.2
  have hfr : Continuous fun y : S2 => φp (p1NPre p1NLoc (ηe u₀.2) (Sum.inr y)) :=
    (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) (pt 2 : S2)).comp_continuous
      ((p1ng1_continuous_pre hc₀).comp continuous_inr) fun y => p1ng1_inr_source _ y
  have hK : IsCompact (range fun y : S2 => φp (p1NPre p1NLoc (ηe u₀.2) (Sum.inr y))) :=
    isCompact_range hfr
  have hKs : ∀ v ∈ range fun y : S2 => φp (p1NPre p1NLoc (ηe u₀.2) (Sum.inr y)),
      g.φ ((φp).symm v) ∈ (φp).source := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨w, rfl⟩ := (Cm (κf u₀)).surjective y
    have h1 : (φp).symm (φp (p1NPre p1NLoc (ηe u₀.2) (Sum.inr (Cm (κf u₀) w)))) = _ :=
      (φp).left_inv (p1ng1_inr_source _ _)
    have h2 := H.relM u₀ hu₀ w (Or.inl h0')
    rw [p1bxMM, if_pos h0', p1bxMM, if_pos h0] at h2
    change g.φ ((φp).symm (φp (p1NPre p1NLoc (ηe u₀.2) (Sum.inr (Cm (κf u₀) w))))) ∈ _
    rw [h1, ← h2]
    exact p1ng1_inr_source _ _
  obtain ⟨O, Ge, hO, hKO, hGe, hsrc, heq⟩ := p1ng1_exists_ext g.smooth_φ hK hKs
  obtain ⟨S₀, hS₀, hev⟩ := p1ng1_exists_nbhd hA C.δ C.h0 C.hmono hD hs0 hO u₀.2
    fun y => hKO ⟨y, rfl⟩
  refine ⟨O, Ge, S₀, ⟨hO, hGe, hsrc, heq⟩, hS₀, ?_⟩
  filter_upwards [hev] with x hx hsm a ha
  obtain ⟨x1, x2, x3⟩ := hx
  obtain ⟨ζ, d, hζ, -⟩ := hsm
  have hh : ∀ s t : ℝ, S₀ ≤ s → 1 / 2 ≤ p1nsHt (zyPS (s + 1, t)) := fun s t hs => by
    linarith [p1bx11_ht' (s := s) (by linarith) t]
  have key : ∀ s t : ℝ, S₀ ≤ s → (a ≠ 0 ∧ s ≤ glLength a - S₀) →
      p1bu1G a (ηe x) (zyPS (s + 1, t)) ∈ (φp).source ∧
        φp (p1bu1G a (ηe x) (zyPS (s + 1, t))) ∈ O := fun s t hs h =>
    ⟨p1bu1G_source _ (hh s t hs), x3 stdCutoff isCutoff_stdCutoff a d ζ hζ s hs h.2 t⟩
  constructor
  · intro s t hs h
    by_cases ha0 : a = 0
    · rw [p1bxMP, if_pos ha0]
      exact ⟨p1bxPre_inl_source _ (hh s t hs), x2 s hs t⟩
    · rw [p1bxMP, if_neg ha0]
      exact key s t hs ⟨ha0, h.resolve_left ha0⟩
  · intro s t hs h
    by_cases ha0 : a = 0
    · rw [p1bxMM, if_pos ha0]
      exact ⟨p1bxPre_inr_source _ _, x1 _⟩
    · rw [p1bxMM, if_neg ha0, zyI_PS (p1bx11_mem ha ha0)]
      have e : ((glLength a + 2 - (1 - s, -t).1, glTwist a - (1 - s, -t).2) : ℝ × ℝ) =
          ((glLength a + s) + 1, glTwist a - -t) := Prod.ext (by
        change glLength a + 2 - (1 - s) = glLength a + s + 1; ring) rfl
      rw [e]
      exact key _ _ (by linarith [h.resolve_left ha0]) ⟨ha0, by linarith⟩

/-- **The relations `P1bxMix`** for small parameters. -/
theorem P1bxTr.mix {q : QQ} (hq : q ∈ G) {S S' ε : ℝ} (hS : 1 ≤ S) (hSS : S + 1 ≤ S')
    (hε : ∀ b ∈ t4kΛ, ‖b‖ < ε → (∀ z, p1nsHt z ≤ p1nnHs S' → zyB b z = 1) ∧
      ∀ w, p1nsHt w ≤ p1nnHs S' → zyB b (t4kI b w) = 0) {c : ℂ} (hc : c ∈ t4kΛ) (hcε : ‖c‖ < ε)
    (hq1 : ‖q.1‖ < ε) (hq2 : ‖(f q).1‖ < ε)
    (hd : ∀ z, p1nsHt z ≤ p1nnHs (S + 1) → p1nsHt (Dm (κf q) z) ≤ p1nnHs S')
    (hcm : ∀ z, p1nsHt z ≤ p1nnHs (S + 1) → p1nsHt (Cm (κf q) z) ≤ p1nnHs S') :
    P1bxMix g (Dm (κf q)) (Cm (κf q)) q.1 (f q).1 c (ηe q.2) (ηe (f q).2) S := by
  have hlow : ∀ z, p1bxTh S z ≠ 1 → p1nsHt z ≤ p1nnHs (S + 1) := fun z hz => by
    by_contra hh
    exact hz (p1bxTh_one (not_le.1 hh).le)
  have hlow' : ∀ z, p1nsHt z ≤ p1nnHs (S + 1) → p1nsHt z ≤ p1nnHs S' := fun z hz =>
    hz.trans (p1nnHs_mono' hSS)
  have b1 := H.neck.lt_half q hq
  have b2 := H.neck.lt_half' q hq
  refine ⟨hS, b1, b2, hc, H.neck.zero_iff q hq, H.relP q hq, H.relM q hq, H.conj q hq,
    fun z hz => ?_, fun w hw => ?_⟩
  · have h1 := hlow z hz
    refine ⟨(hε c hc hcε).1 z (hlow' z h1), (hε c hc hcε).1 _ (hd z h1), ?_, ?_⟩
    · by_cases h : q.1 = 0
      · exact Or.inl h
      · exact Or.inr ((hε _ (p1bx11_mem b1 h) hq1).1 _ (hd z h1))
    · by_cases h : (f q).1 = 0
      · exact Or.inl h
      · exact Or.inr ((hε _ (p1bx11_mem b2 h) hq2).1 _ (hlow' z h1))
  · have h1 := hlow w hw
    refine ⟨(hε c hc hcε).2 w (hlow' w h1), (hε c hc hcε).2 _ (hcm w h1), ?_, ?_⟩
    · by_cases h : q.1 = 0
      · exact Or.inl h
      · exact Or.inr ((hε _ (p1bx11_mem b1 h) hq1).2 _ (hcm w h1))
    · by_cases h : (f q).1 = 0
      · exact Or.inl h
      · exact Or.inr ((hε _ (p1bx11_mem b2 h) hq2).2 _ (hlow' w h1))

end Tr

end GWMemoir
