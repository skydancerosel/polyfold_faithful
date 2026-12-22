import GWMemoir.P1BunY10
import GWMemoir.P1BunY12
import GWMemoir.Glue257Lift

/-!
# The neck maps along a lift, on the whole cylinder

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 (p. 58) and
Theorem 5.1 (p. 142), for the transitions between two ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`.

The neck part of a fibre map of the bundle is the pull-back of forms by the neck maps
(`GWMemoir.p1byNeckP`, `GWMemoir.p1byNeckM`); it needs the neck maps as maps of the whole cylinder
with the hypotheses of Theorem 5.1.  Here these maps are produced along a lift
`GWMemoir.P1ng1Lift`.

* `P1byNeckL D Δ B N Ψ⁺ Ψ⁻`: on the open set `B` of parameters the maps `Ψ^±` agree with `φ^±`
  on the windows of size `Δ` beyond the middle, satisfy the hypotheses of Theorem 5.1, move the points
  by at most `N`, and `|R(b) - R(a)| ≤ 2 N`; **`p1by_exists_neckL`**: they exist near every `(0, v₀)`
  for data with the normal form (5.4)–(5.5);
* `P1byNeckAt`: the same along a lift, with the parameter `κ(q) = (α_{h₁}(a′), v x)`: the domain map
  of the main sphere is `y(s + h₁, t) ↦ y(Ψ⁺(κ, (s, t)))`, the domain map of the ghost sphere is
  `y(h₁ - s, -t) ↦ y(-Ψ⁻(κ, (s, t)))` for `s < 0`; **`p1by_exists_neckAt`**;
* **`P1byNeckAt.fibP`**, **`P1byNeckAt.fibM`**: the neck pieces of the fibre map are sc-smooth with
  their `[1]`-part near `(0, x₀)`; `P1byNeckAt.winP`, `P1byNeckAt.winM`: the windows on which their
  values are the pull-back of the hat gluing.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Neck.Trans257 GWMemoir.Comp51

noncomputable section

namespace GWMemoir

/-! ## 1. Whole-cylinder neck maps for data in the normal form -/

section Gen

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **Whole-cylinder neck maps on the parameters `B`**: see the module docstring. -/
structure P1byNeckL (D : tr257_Data W) (Δ : ℝ) (B : Set (ℂ × W)) (N : ℕ)
    (Ψp Ψm : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ) : Prop where
  sub : B ⊆ D.dom
  mapP : c51_MapHyp B Ψp
  mapM : c51_MapHyp B Ψm
  dispP : ∀ p ∈ B, ∀ x, |(Ψp (p, x)).1 - x.1| ≤ N
  dispM : ∀ p ∈ B, ∀ x, |(Ψm (p, x)).1 - x.1| ≤ N
  eqP : ∀ p ∈ B, ∀ x : ℝ × ℝ, 0 < x.1 →
    (p.1 = 0 ∨ (x.1 < glLength p.1 ∧ x.1 < glLength p.1 / 2 + Δ)) →
    Ψp (p, x) = p1neyRe (D.Fp p) x
  eqM : ∀ p ∈ B, ∀ x : ℝ × ℝ, x.1 < 0 →
    (p.1 = 0 ∨ (-glLength p.1 < x.1 ∧ -(glLength p.1 / 2 + Δ) < x.1)) →
    Ψm (p, x) = p1neyRe (D.Fm p) x
  len : ∀ p ∈ B, p.1 ≠ 0 → |glLength (D.b p) - glLength p.1| ≤ 2 * N

/-- **Whole-cylinder neck maps exist near `(0, v₀)`** for every window size. -/
theorem p1by_exists_neckL {D : tr257_Data W} (hG : germ257_NFGerm D) {v₀ : W} (hv₀ : v₀ ∈ D.V)
    {Δ : ℝ} (hΔ : 1 ≤ Δ) :
    ∃ (B : Set (ℂ × W)) (N : ℕ) (Ψp Ψm : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ),
      ((0 : ℂ), v₀) ∈ B ∧ P1byNeckL D Δ B N Ψp Ψm := by
  obtain ⟨w, hvw, dp, dm, rp, rm, hE⟩ := hG v₀ hv₀ (Δ + 1) (by linarith)
  have hτ : |Δ - 1| = Δ - 1 := abs_of_nonneg (by linarith)
  have hL := wide257_lifts (τ := Δ - 1) hE (by rw [hτ]; linarith)
  set D' := germ257_restrict D w with hD'
  have hp₀ : ((0 : ℂ), v₀) ∈ D'.dom := ⟨by rw [norm_zero]; exact w.pos, hvw⟩
  obtain ⟨M₁, h₁⟩ := hL.pos.disp _ hp₀
  obtain ⟨M₂, h₂⟩ := hL.neg.disp _ hp₀
  obtain ⟨S, hS, hSo, hS0⟩ := _root_.eventually_nhds_iff.1 (h₁.and h₂)
  obtain ⟨N, hN⟩ := exists_nat_ge (max M₁ M₂)
  have hBo : IsOpen (D'.dom ∩ S) := D'.isOpen_dom.inter hSo
  have hd1 : ∀ p ∈ D'.dom ∩ S, ∀ x, |(lift257_Ψ dp rp (p, x)).1 - x.1| ≤ N := fun p hp x =>
    ((hS p hp.2).1 x).trans ((le_max_left _ _).trans hN)
  have hd2 : ∀ p ∈ D'.dom ∩ S, ∀ x, |(lift257_Ψ dm rm (p, x)).1 - x.1| ≤ N := fun p hp x =>
    ((hS p hp.2).2 x).trans ((le_max_right _ _).trans hN)
  have eP : ∀ p ∈ D'.dom ∩ S, ∀ x : ℝ × ℝ, 0 < x.1 →
      (p.1 = 0 ∨ (x.1 < glLength p.1 ∧ x.1 < glLength p.1 / 2 + Δ)) →
      lift257_Ψ dp rp (p, x) = p1neyRe (D.Fp p) x := fun p hp x hx h =>
    hL.eqP p hp.1 x hx (h.imp id fun h => ⟨h.1, by rw [hτ]; linarith [h.2]⟩)
  have eM : ∀ p ∈ D'.dom ∩ S, ∀ x : ℝ × ℝ, x.1 < 0 →
      (p.1 = 0 ∨ (-glLength p.1 < x.1 ∧ -(glLength p.1 / 2 + Δ) < x.1)) →
      lift257_Ψ dm rm (p, x) = p1neyRe (D.Fm p) x := fun p hp x hx h =>
    hL.eqM p hp.1 x hx (h.imp id fun h => ⟨h.1, by rw [hτ]; linarith [h.2]⟩)
  refine ⟨D'.dom ∩ S, N, lift257_Ψ dp rp, lift257_Ψ dm rm, ⟨hp₀, hS0⟩,
    ⟨fun p hp => w.dom_sub hp.1, glue257_mapHyp_mono inter_subset_left hBo hL.pos.toc51_MapHyp,
      glue257_mapHyp_mono inter_subset_left hBo hL.neg.toc51_MapHyp, hd1, hd2, eP, eM,
      fun p hp ha => ?_⟩⟩
  -- the lengths, from the two maps at the middle circle
  have hpD : p ∈ D.dom := w.dom_sub hp.1
  have hR := four_lt_glLength ha (tr257_lt_half hpD)
  set R := glLength p.1 with hRdef
  have hz : (((R / 2 : ℝ) : ℂ)) ∈ tr257_stripP p.1 :=
    ⟨by rw [Complex.ofReal_re]; linarith, Or.inr (by rw [Complex.ofReal_re, ← hRdef]; linarith)⟩
  obtain ⟨k, hk⟩ := D.compat p hpD ha _ hz
  have k1 := hd1 p hp (R / 2, 0)
  rw [eP p hp (R / 2, 0) (by change 0 < R / 2; linarith)
    (Or.inr ⟨by change R / 2 < R; linarith, by change R / 2 < R / 2 + Δ; linarith⟩)] at k1
  have k2 := hd2 p hp (-(R / 2), -glTwist p.1)
  rw [eM p hp (-(R / 2), -glTwist p.1) (by change -(R / 2) < 0; linarith)
    (Or.inr ⟨by change -R < -(R / 2); linarith,
      by change -(R / 2 + Δ) < -(R / 2); linarith⟩)] at k2
  have ea : (((R / 2, 0) : ℝ × ℝ).1 : ℂ) + (((R / 2, 0) : ℝ × ℝ).2 : ℂ) * Complex.I =
      ((R / 2 : ℝ) : ℂ) := by simp
  have eb : (((-(R / 2), -glTwist p.1) : ℝ × ℝ).1 : ℂ) +
      (((-(R / 2), -glTwist p.1) : ℝ × ℝ).2 : ℂ) * Complex.I =
      ((R / 2 : ℝ) : ℂ) - (R + glTwist p.1 * Complex.I) := by push_cast; ring
  simp only [p1neyRe] at k1 k2
  rw [ea] at k1
  rw [eb] at k2
  have hre := congrArg Complex.re hk
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, mul_zero, mul_one,
    sub_self, add_zero] at hre
  rw [abs_le] at k1 k2 ⊢
  constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]

end Gen

/-! ## 2. Points of the necks -/

section Pts

/-- `y(s, t + k) = y(s, t)` for integers `k`. -/
lemma p1by_pt_add_int (s t : ℝ) (k : ℤ) : p1ng1Pt s (t + k) = p1ng1Pt s t := by
  have e : ∀ s t : ℝ, p1ng1Pt s t = nodeU_chart.symm (p1ncLfEp ((s : ℂ) + (t : ℂ) * Complex.I)) :=
    fun s t => by rw [p1ng1Pt, p1nez_ep_eq]
  rw [e, e]
  congr 1
  rw [p1ncLfEp, p1ncLfEp, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-k, by push_cast; ring⟩

/-- **The gluing identification on the neck**: `I_{c(a)} y(s, t) = y(R(a) - s, ϑ(a) - t)`. -/
lemma p1by_glue_pt {a : ℂ} (ha : a ≠ 0) (s t : ℝ) :
    nodeSaMfd_mob 0 (sdnl_cZ a) 1 0 (p1ng1Pt s t) =
      p1ng1Pt (glLength a - s) (glTwist a - t) := by
  have h1 : nodeU_chart (p1ng1Pt s t) = expPolar (s + 1, t) := nodeSa_chi_chi_symm _
  have h0 : expPolar (s + 1, t) ≠ 0 := by
    rw [p1nez_ep_eq]; exact p1nc_lf_Ep_ne _
  rw [nodeSaMfd_mob_of (p1ng1_pt_ne s t) (by rw [h1, neg_zero, zero_div]; exact h0), h1,
    p1ng1Pt, ← p1nez_c_div, sdnl_cZ_eq ha]
  congr 1
  simp [nodeSaMfd_F]

/-- The gluing identification is injective. -/
lemma p1by_glue_inj {a : ℂ} (ha : a ≠ 0) :
    Injective (nodeSaMfd_mob 0 (sdnl_cZ a) 1 0) := by
  have hc : sdnl_cZ a ≠ 0 := fun h => ha (p1pm_cZ_eq_zero.1 h)
  refine LeftInverse.injective (g := nodeSaMfd_mob 0 (-sdnl_cZ a) (-1) 0) fun y => ?_
  have h := nodeSaMfd_mob_inv_mob (p := 0) (q := sdnl_cZ a) (r := 1) (t := 0) one_ne_zero (by simpa using hc) y
  exact h

end Pts

/-! ## 3. The neck maps along a lift -/

section Lift

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hGC : GlueCharts A) (hσD : P1NSigDisc A) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **The parameter of the shifted neck maps**: `κ(q) = (α_{h₁}(a′), v x)`. -/
def p1byKn (Z : E2 → ℂ) (v : EU 0 → E2) (h₁ : ℝ) (q : ((ScBanach.const ℂ).prod EU) 0) : ℂ × E2 :=
  (h257_α h₁ (p1nexPar Z v q).1, (p1nexPar Z v q).2)

/-- **The neck maps along a lift** near `(0, x₀)`: see the module docstring. -/
structure P1byNeckAt (h : ℂ × ℂ → ℂ) (Z : E2 → ℂ) (v : EU 0 → E2) (x₀ : EU 0)
    (V : Set (((ScBanach.const ℂ).prod EU) 0)) (Δ h₁ : ℝ)
    (G : Set (((ScBanach.const ℂ).prod EU) 0)) (B : Set (ℂ × E2)) (N : ℕ)
    (Ψp Ψm : (ℂ × E2) × (ℝ × ℝ) → ℝ × ℝ) : Prop where
  one_le : 1 ≤ h₁
  isOpen : IsOpen G
  mem : ((0 : ℂ), x₀) ∈ G
  sub : G ⊆ V
  smooth : IsScSmooth (F := ScBanach.const (ℂ × E2)) G (p1byKn hA hD Z v h₁)
  maps : MapsTo (p1byKn hA hD Z v h₁) G B
  mapP : c51_MapHyp B Ψp
  mapM : c51_MapHyp B Ψm
  dispP : ∀ p ∈ B, ∀ x, |(Ψp (p, x)).1 - x.1| ≤ N
  dispM : ∀ p ∈ B, ∀ x, |(Ψm (p, x)).1 - x.1| ≤ N
  lt_half : ∀ q ∈ G, ‖q.1‖ < 1 / 2
  zero_iff : ∀ q ∈ G, (p1byKn hA hD Z v h₁ q).1 = 0 ↔ q.1 = 0
  /-- The lengths of the two necks differ by a bounded amount. -/
  len : ∀ q ∈ G, q.1 ≠ 0 → |glLength q.1 - glLength (p1byKn hA hD Z v h₁ q).1| ≤ 2 * N
  len_shift : ∀ q ∈ G, q.1 ≠ 0 →
    glLength (p1byKn hA hD Z v h₁ q).1 = glLength (p1nexPar Z v q).1 - 2 * h₁
  /-- The domain map of the main sphere on the neck. -/
  main : ∀ q ∈ G, ∀ s t : ℝ, 0 < s →
    (q.1 = 0 ∨ (s < glLength (p1byKn hA hD Z v h₁ q).1 ∧
      s < glLength (p1byKn hA hD Z v h₁ q).1 / 2 + Δ)) →
    p1Mob (p1nf4Cf h Z (p1nexPar Z v q)) (p1ng1Pt (s + h₁) t) =
      p1ng1Pt (Ψp (p1byKn hA hD Z v h₁ q, (s, t))).1 (Ψp (p1byKn hA hD Z v h₁ q, (s, t))).2
  /-- The domain map of the ghost sphere on the neck. -/
  ghost : ∀ q ∈ G, ∀ s t : ℝ, s < 0 →
    (q.1 = 0 ∨ (-glLength (p1byKn hA hD Z v h₁ q).1 < s ∧
      -(glLength (p1byKn hA hD Z v h₁ q).1 / 2 + Δ) < s)) →
    p1Mob (p1ng1Cg h Z (p1nexPar Z v q)) (p1ng1Pt (h₁ - s) (-t)) =
      p1ng1Pt (-(Ψm (p1byKn hA hD Z v h₁ q, (s, t))).1) (-(Ψm (p1byKn hA hD Z v h₁ q, (s, t))).2)

/-- **The neck maps along a lift exist** near `(0, x₀)`, for every window size `Δ ≥ 1`. -/
theorem p1by_exists_neckAt {c c' : p1Conf3} {N₂ : Set (EU 0)} {x₀ x₀' : EU 0} {h : ℂ × ℂ → ℂ}
    {z₀ : ℂ} {ρ : ℝ} {Z : E2 → ℂ} {v : EU 0 → E2} {V : Set (((ScBanach.const ℂ).prod EU) 0)}
    {F : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0}
    (L : P1ng1Lift hA hD hGC hσD hβ c c' N₂ x₀ x₀' h z₀ ρ Z v V F) {Δ : ℝ} (hΔ : 1 ≤ Δ) :
    ∃ (h₁ : ℝ) (G : Set (((ScBanach.const ℂ).prod EU) 0)) (B : Set (ℂ × E2)) (N : ℕ)
      (Ψp Ψm : (ℂ × E2) × (ℝ × ℝ) → ℝ × ℝ),
      P1byNeckAt hA hD h Z v x₀ V Δ h₁ G B N Ψp Ψm := by
  have hρ := L.rho_pos
  obtain ⟨M, -, δ', hδ', h₁, hh₁, hall⟩ := p1nex_data_nf hρ L.inv L.Z_smooth
    (isCompact_closedBall (v x₀) 1)
  have hh0 : 0 ≤ h₁ := by linarith
  -- the ball of positions
  have hZc : ContinuousAt Z (v x₀) := L.Z_smooth.continuous.continuousAt
  obtain ⟨r, hr, hrb⟩ := Metric.continuousAt_iff.1 hZc (min δ' (ρ / 4)) (lt_min hδ' (by linarith))
  set VW : Set E2 := ball (v x₀) (min r 1) with hVW
  have hVZ : ∀ w ∈ VW, ‖Z w - z₀‖ < min δ' (ρ / 4) := fun w hw => by
    have := hrb (show dist w (v x₀) < r from (mem_ball.1 hw).trans_le (min_le_left _ _))
    rwa [L.Z_base, dist_eq_norm] at this
  obtain ⟨ε, hε, H, HD⟩ := hall VW isOpen_ball
    (fun w hw => mem_closedBall.2 ((mem_ball.1 hw).le.trans (min_le_right _ _)))
    (fun w hw => (hVZ w hw).trans_le (min_le_left _ _)) h₁ le_rfl
  have hv₀ : v x₀ ∈ VW := mem_ball_self (lt_min hr one_pos)
  obtain ⟨B, N, Ψp, Ψm, hB0, K⟩ := p1by_exists_neckL (germ257_nfGerm_of_decay hh₁ HD)
    (v₀ := v x₀) hv₀ hΔ
  have hερ : ε ≤ h257_ρ h₁ := H.ε_le
  -- the parameter set
  set g : ℂ × E2 → ℂ × E2 := fun p => (h257_α h₁ p.1, p.2) with hg
  have hgs : ContDiffOn ℝ ∞ g (tr257_dom ε VW) :=
    ((h257_contDiffOn_α hh0).comp contDiffOn_fst fun p hp =>
      (show ‖p.1‖ < h257_ρ h₁ from lt_of_lt_of_le hp.1 hερ)).prodMk contDiffOn_snd
  have hdo : IsOpen (tr257_dom ε VW) :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_ball.preimage continuous_snd)
  set O : Set (ℂ × E2) := (tr257_dom ε VW ∩ g ⁻¹' B) ∩ {p | ‖sdnl_cZ p.1‖ < ρ / 4} with hO
  have hOo : IsOpen O := (hgs.continuousOn.isOpen_inter_preimage hdo K.mapP.isOpen).inter
    (isOpen_lt (continuous_norm.comp (sdnl_contDiff_cZ.continuous.comp continuous_fst))
      continuous_const)
  have hO0 : ((0 : ℂ), v x₀) ∈ O := by
    refine ⟨⟨⟨by rw [norm_zero]; exact hε, hv₀⟩, ?_⟩, ?_⟩
    · change (h257_α h₁ 0, v x₀) ∈ B
      rw [h257_α_zero]; exact hB0
    · change ‖sdnl_cZ 0‖ < ρ / 4
      rw [sdnl_cZ_zero, norm_zero]; linarith
  set G : Set (((ScBanach.const ℂ).prod EU) 0) := V ∩ p1nexPar Z v ⁻¹' O with hG
  have hPc : ContinuousOn (p1nexPar Z v) V := (L.par_smooth 0).continuousOn_base
  have hGo : IsOpen G := hPc.isOpen_inter_preimage L.isOpen hOo
  have hGd : IsScDomain ((ScBanach.const ℂ).prod EU) G := (relOpen_of_isOpen hGo).isScDomain
  have hP2 : ∀ q, (p1nexPar Z v q).2 = v q.2 := fun q => rfl
  -- the parameter of the source neck
  have hAα : ∀ q ∈ G, ((h257_A h₁ (p1byKn hA hD Z v h₁ q).1, (p1byKn hA hD Z v h₁ q).2) : ℂ × E2) =
      p1nexPar Z v q := fun q hq => by
    have hok := h257_ok_of_le hh0 (hq.2.1.1.1.le.trans hερ)
    refine Prod.ext ?_ rfl
    exact h257_A_α hh0 hok
  have hZq : ∀ q ∈ G, ‖Z (p1nexPar Z v q).2 - z₀‖ ≤ ρ / 4 := fun q hq =>
    ((hVZ _ hq.2.1.1.2).trans_le (min_le_right _ _)).le
  have hb : ∀ q ∈ G, p1nexB h Z (p1nexPar Z v q) = q.1 := fun q hq => by
    refine p1pm_cZ_injective ?_
    rw [p1ney_cZ_B hρ L.inv H hq.2.1.1 (le_of_lt hq.2.2) (hZq q hq), L.par_eq q hq.1, L.fst q hq.1]
    rfl
  have hz : ∀ q ∈ G, (p1byKn hA hD Z v h₁ q).1 = 0 ↔ q.1 = 0 := fun q hq => by
    rw [L.zero_iff q hq.1, L.fst q hq.1]
    have hok := h257_ok_of_le hh0 (hq.2.1.1.1.le.trans hερ)
    exact ⟨fun h0 => by_contra fun ha => h257_α_ne hok ha h0,
      fun h0 => by change h257_α h₁ _ = 0; rw [h0, h257_α_zero]⟩
  have hFp : ∀ q ∈ G, (h257_shift (p1ncLfData H)).Fp (p1byKn hA hD Z v h₁ q) = fun z =>
      p1ncLfNp (p1ncLfKc z₀ ρ (p1nexK1 h) Z) (p1ncLfKc z₀ ρ (p1nexK2 h) Z)
        (p1ncLfKc z₀ ρ (p1nexSp h) Z) (p1nexPar Z v q) (z + h₁) := fun q hq => by
    funext z
    exact congrArg (fun p => p1ncLfNp (p1ncLfKc z₀ ρ (p1nexK1 h) Z) (p1ncLfKc z₀ ρ (p1nexK2 h) Z)
        (p1ncLfKc z₀ ρ (p1nexSp h) Z) p (z + h₁)) (hAα q hq)
  have hFm : ∀ q ∈ G, (h257_shift (p1ncLfData H)).Fm (p1byKn hA hD Z v h₁ q) = fun z =>
      p1ncLfNm (p1ncLfKc z₀ ρ (p1nexK1 h) Z) (p1ncLfKc z₀ ρ (p1nexK2 h) Z)
        (p1ncLfKc z₀ ρ (p1nexSm h) Z) (p1nexPar Z v q) (z - h₁) := fun q hq => by
    funext z
    exact congrArg (fun p => p1ncLfNm (p1ncLfKc z₀ ρ (p1nexK1 h) Z) (p1ncLfKc z₀ ρ (p1nexK2 h) Z)
        (p1ncLfKc z₀ ρ (p1nexSm h) Z) p (z - h₁)) (hAα q hq)
  have hsb : ∀ q ∈ G, (h257_shift (p1ncLfData H)).b (p1byKn hA hD Z v h₁ q) = q.1 := fun q hq =>
    (congrArg (p1nexB h Z) (hAα q hq)).trans (hb q hq)
  -- the main sphere, on the whole neck
  have hmain : ∀ q ∈ G, ∀ s t : ℝ, 0 < s →
      (q.1 = 0 ∨ s < glLength (p1byKn hA hD Z v h₁ q).1) →
      p1Mob (p1nf4Cf h Z (p1nexPar Z v q)) (p1ng1Pt (s + h₁) t) =
        p1ng1Pt (p1neyRe ((h257_shift (p1ncLfData H)).Fp (p1byKn hA hD Z v h₁ q)) (s, t)).1
          (p1neyRe ((h257_shift (p1ncLfData H)).Fp (p1byKn hA hD Z v h₁ q)) (s, t)).2 :=
    fun q hq s t hs hsR => by
      rw [hFp q hq]
      refine p1ng1_dom_neck hρ L.inv L.h_smooth L.Z_smooth H hq.2.1.1 hq.2.2 (hZq q hq)
        (L.memD q hq.1) hs (hsR.imp (fun h0 => ?_) id) t
      rw [← L.fst q hq.1]; exact (L.zero_iff q hq.1).1 h0
  have hκB : ∀ q ∈ G, p1byKn hA hD Z v h₁ q ∈ B := fun q hq => hq.2.1.2
  refine ⟨h₁, G, B, N, Ψp, Ψm, ⟨hh₁, hGo, ⟨L.mem, ?_⟩, inter_subset_left, ?_, fun q hq => hq.2.1.2,
    K.mapP, K.mapM, K.dispP, K.dispM, fun q hq => ?_, hz, fun q hq ha => ?_, fun q hq ha => ?_,
    fun q hq s t hs hc => ?_, fun q hq s t hs hc => ?_⟩⟩
  · change p1nexPar Z v ((0 : ℂ), x₀) ∈ O
    rw [p1nexPar_zero]; exact hO0
  · have h1 : IsScSmooth (E := ScBanach.const (ℂ × E2)) (F := ScBanach.const (ℂ × E2))
        (tr257_dom ε VW) g :=
      isScSmooth_of_contDiffOn_const_finiteDim (h257_isScDomain_dom isOpen_ball) hgs
    exact IsScSmooth.comp hGd (h257_isScDomain_dom isOpen_ball) h1
      (IsScSmooth.of_subset hGd inter_subset_left L.par_smooth) fun q hq => hq.2.1.1
  · rw [← hb q hq]; exact H.b_lt _ hq.2.1.1
  · have := K.len _ (hκB q hq) fun h0 => ha ((hz q hq).1 h0)
    rwa [hsb q hq] at this
  · refine h257_len_α (h257_ok_of_le hh0 (hq.2.1.1.1.le.trans hερ)) fun h0 => ha ?_
    rw [L.zero_iff q hq.1, L.fst q hq.1]; exact h0
  · rw [K.eqP _ (hκB q hq) (s, t) hs (hc.imp (hz q hq).2 id)]
    exact hmain q hq s t hs (hc.imp id And.left)
  · rw [K.eqM _ (hκB q hq) (s, t) hs (hc.imp (hz q hq).2 id)]
    change _ = p1ng1Pt (-(p1neyRe ((h257_shift (p1ncLfData H)).Fm (p1byKn hA hD Z v h₁ q)) (s, t)).1)
      (-(p1neyRe ((h257_shift (p1ncLfData H)).Fm (p1byKn hA hD Z v h₁ q)) (s, t)).2)
    by_cases ha : q.1 = 0
    · have hP0 : (p1nexPar Z v q).1 = 0 := by rw [← L.fst q hq.1]; exact (L.zero_iff q hq.1).1 ha
      rw [L.ghost_zero q hq.1 ha, hFm q hq]
      have e : p1neyRe (fun z => p1ncLfNm (p1ncLfKc z₀ ρ (p1nexK1 h) Z)
          (p1ncLfKc z₀ ρ (p1nexK2 h) Z) (p1ncLfKc z₀ ρ (p1nexSm h) Z) (p1nexPar Z v q) (z - h₁))
          (s, t) = (s - h₁, t) := by
        simp only [p1neyRe]
        rw [p1ng1_Nm_zero H hq.2.1.1 hP0]
        simp
      rw [e, neg_sub]
    · have hκ0 : (p1byKn hA hD Z v h₁ q).1 ≠ 0 := fun h0 => ha ((hz q hq).1 h0)
      have hP0 : (p1nexPar Z v q).1 ≠ 0 := fun h0 => ha (by
        rw [L.zero_iff q hq.1, L.fst q hq.1]; exact h0)
      have hok := h257_ok_of_le hh0 (hq.2.1.1.1.le.trans hερ)
      have hlen : glLength (p1byKn hA hD Z v h₁ q).1 = glLength (p1nexPar Z v q).1 - 2 * h₁ :=
        h257_len_α hok hP0
      have htw : glTwist (p1byKn hA hD Z v h₁ q).1 = glTwist (p1nexPar Z v q).1 := h257_twist_α hok
      have hs' := (hc.resolve_left ha).1
      set R := glLength (p1byKn hA hD Z v h₁ q).1 with hR
      set θ := glTwist (p1byKn hA hD Z v h₁ q).1 with hθ
      have hzz : (((R + s : ℝ) : ℂ) + ((θ + t : ℝ) : ℂ) * Complex.I) ∈
          tr257_stripP (p1byKn hA hD Z v h₁ q).1 :=
        ⟨by simp; linarith, Or.inr (by simp; linarith)⟩
      obtain ⟨k, hk⟩ := (h257_shift (p1ncLfData H)).compat _ (K.sub (hκB q hq)) hκ0 _ hzz
      have h1 := hmain q hq (R + s) (θ + t) (by linarith) (Or.inr (by linarith))
      have h2 := L.conj q hq.1 ha (p1ng1Pt (h₁ - s) (-t))
      rw [L.fst q hq.1, p1by_glue_pt hP0,
        show glLength (p1nexPar Z v q).1 - (h₁ - s) = R + s + h₁ by rw [hlen]; ring,
        show glTwist (p1nexPar Z v q).1 - -t = θ + t by rw [htw]; ring, h1] at h2
      refine p1by_glue_inj ha (h2.symm.trans ?_)
      rw [p1by_glue_pt ha]
      rw [hsb q hq] at hk
      have ez : (((R + s : ℝ) : ℂ) + ((θ + t : ℝ) : ℂ) * Complex.I) - (R + θ * Complex.I) =
          ((s : ℂ) + (t : ℂ) * Complex.I) := by push_cast; ring
      rw [ez] at hk
      have hre := congrArg Complex.re hk
      have him := congrArg Complex.im hk
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        Complex.add_im, Complex.sub_im, Complex.mul_im, mul_zero, mul_one, zero_mul,
        sub_self, add_zero, zero_add, sub_zero] at hre him
      simp only [p1neyRe]
      rw [hre, him, ← p1by_pt_add_int _ _ k]
      congr 1 <;> ring

/-! ## 4. The neck pieces of the fibre map along a lift -/

variable {hA hD}
variable {h : ℂ × ℂ → ℂ} {Z : E2 → ℂ} {v : (p1NEuSc hA δ h0 hmono hD) 0 → E2}
  {x₀ : (p1NEuSc hA δ h0 hmono hD) 0}
  {V G : Set (((ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)) 0)} {Δ h₁ : ℝ}
  {B : Set (ℂ × E2)} {N : ℕ} {Ψp Ψm : (ℂ × E2) × (ℝ × ℝ) → ℝ × ℝ}

/-- `s ≤ R(κ)/2 + Δ` gives `Ψ⁺₁ ≤ R(a)/2 + N'` for `N' ≥ 2 N + Δ`. -/
lemma P1byNeckAt.winP (K : P1byNeckAt hA hD h Z v x₀ V Δ h₁ G B N Ψp Ψm) {N' : ℝ}
    (hN' : 2 * N + Δ ≤ N') {q : ((ScBanach.const ℂ).prod EU) 0} (hq : q ∈ G) (ha : q.1 ≠ 0)
    {x : ℝ × ℝ} (hx : x.1 ≤ glLength (p1byKn hA hD Z v h₁ q).1 / 2 + Δ) :
    (Ψp (p1byKn hA hD Z v h₁ q, x)).1 ≤ glLength q.1 / 2 + N' := by
  have h1 := abs_le.1 (K.dispP _ (K.maps hq) x)
  have h2 := abs_le.1 (K.len q hq ha)
  linarith [h1.2, h2.1]

/-- `s ≥ -(R(κ)/2 + Δ)` gives `Ψ⁻₁ ≥ -(R(a)/2 + N')` for `N' ≥ 2 N + Δ`. -/
lemma P1byNeckAt.winM (K : P1byNeckAt hA hD h Z v x₀ V Δ h₁ G B N Ψp Ψm) {N' : ℝ}
    (hN' : 2 * N + Δ ≤ N') {q : ((ScBanach.const ℂ).prod EU) 0} (hq : q ∈ G) (ha : q.1 ≠ 0)
    {x : ℝ × ℝ} (hx : -(glLength (p1byKn hA hD Z v h₁ q).1 / 2 + Δ) ≤ x.1) :
    -(glLength q.1 / 2 + N') ≤ (Ψm (p1byKn hA hD Z v h₁ q, x)).1 := by
  have h1 := abs_le.1 (K.dispM _ (K.maps hq) x)
  have h2 := abs_le.1 (K.len q hq ha)
  linarith [h1.1, h2.1]

variable (N' ℓ : ℕ) (δs : ℕ → ℝ) (hs0 : 0 ≤ δs 0) (hsm : StrictMono δs)

local notation "ZZ" => Zs δs hs0 hsm ℓ

/-- **The `+` neck piece of the fibre map along a lift** is sc-smooth with its `[1]`-part, across
`a = 0`, for forms of every order `ℓ`. -/
theorem P1byNeckAt.fibP (K : P1byNeckAt hA hD h Z v x₀ V Δ h₁ G B N Ψp Ψm) (i : Fin 2) :
    P1BvFib (V := ℂ) (W := EU) (X := (ZZ).prod ZZ) (Y := ZZ) G fun q =>
      p1byNeckP N' hβ ℓ δs hs0 hsm Ψp i q.1 (p1byKn hA hD Z v h₁ q) :=
  p1byNeckP_fib N' hβ ℓ δs hs0 hsm K.isOpen K.mapP i
    (((ScBanach.const ℂ).prodFstOp EU).isScSmooth (relOpen_of_isOpen K.isOpen).isScDomain)
    K.lt_half K.smooth K.maps

/-- **The `-` neck piece of the fibre map along a lift** is sc-smooth with its `[1]`-part. -/
theorem P1byNeckAt.fibM (K : P1byNeckAt hA hD h Z v x₀ V Δ h₁ G B N Ψp Ψm) (i : Fin 2) :
    P1BvFib (V := ℂ) (W := EU) (X := (ZZ).prod ZZ) (Y := ZZ) G fun q =>
      p1byNeckM N' hβ ℓ δs hs0 hsm Ψm i q.1 (p1byKn hA hD Z v h₁ q) :=
  p1byNeckM_fib N' hβ ℓ δs hs0 hsm K.isOpen K.mapM i
    (((ScBanach.const ℂ).prodFstOp EU).isScSmooth (relOpen_of_isOpen K.isOpen).isScDomain)
    K.lt_half K.smooth K.maps

end Lift

end GWMemoir
