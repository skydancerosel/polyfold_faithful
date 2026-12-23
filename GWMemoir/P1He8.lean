import GWMemoir.P1He7

/-!
# The neck step and the lift to a chart with one node, for target maps depending on the point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 and Lemmas 3.14–3.17, for
the transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a nodal map with one node.

The source is a family `GWMemoir.P1ncSrc`, the parameters are `GWMemoir.P1ncPar`; the changes of
target are `G_A(l(s), y)` on the first and `G_C(l(s), y)` on the second sphere, equal to `g` near
the node (`GWMemoir.P1heNear`), where `l(s)` is an sc-smooth finite dimensional parameter.

* **`p1he_nccore`**: the statement of `GWMemoir.p1nc1_core` for these target maps;
* **`p1he_toN`**: the lift to a chart with one node, `c′ = 1`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength stdCutoff isCutoff_stdCutoff)
open Neck.Trans257

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The neck step -/

section Core

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hs1 : ∀ j, A.s0 j = 1)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGC : GlueCharts B)
  (hsB : ∀ j, B.s0 j = 1)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw)
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "ηB" => p1NEta hB δ h0 hmono hDB

set_option maxHeartbeats 1600000 in
-- the neck step is combined with the choice of the heights
include hGC hδ0 hδ hW hs1 hsB in
/-- **The neck step.** Let `T(s)` have the map `V_T(s) ∘ S_{c′}` near the node, where `V_T =
G_A(l(s),·) ∘ V ∘ D_A` at height `≤ τ`, and the map `G_C(l(s),·) ∘ exp(θ) ∘ D_C` on the second
sphere at height `≤ τ`. Then there is an sc-smooth `X(s)`, equal to `T(s)` below the height of
`y(σ + 1)`, for which every pair of maps `V′`, `u′` with these values satisfies the relation
`P1heNcRel`. -/
theorem p1he_nccore {g : S2 → S2} {GA GC : Q → S2 → S2 → S2} {Λq : Set Q}
    (HG : P1heNear g GA GC Λq)
    {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {V : S 0 → S2 → S2} {θ : S 0 → S2 → E2}
    {a c c' : S 0 → ℂ} {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0}
    (HS : P1ncSrc hA δ h0 hmono hD U s₀ V θ a c x)
    {P : S 0 → ℂ × W} {bf K1 K2 Dp Dm : ℂ × W → ℂ} {M : ℝ} {Vw : Set W} {Λ : Set (ℂ × W)}
    {cA : ℂ × W → p1Conf3} (HP : P1ncPar U s₀ a c c' P bf K1 K2 Dp Dm M Vw Λ cA)
    {l : S 0 → Q} (hlΛ : ∀ s ∈ U, l s ∈ Λq)
    {N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηB x) ζ)
    {x₀' : (p1NEuSc hB δ h0 hmono hDB) 0} (hx₀' : x₀' ∈ N₂)
    (hx₀V : ∀ y, 399 / 400 ≤ p1nsHt y → p1NPre p1NLoc (ηB x₀') (Sum.inl y) =
      GA (l s₀) (p1nc1Sc (c' s₀) y) (V s₀ (p1Mob (cA (P s₀)) (p1nc1Sc (c' s₀) y))))
    (hx₀u : ∀ y, p1NPre p1NLoc (ηB x₀') (Sum.inr y) =
      GC (l s₀) y ((φp).symm (θ s₀ (p1Mob (p1ttCg K1 K2 Dm (P s₀)) y)))) :
    ∃ σ τ : ℝ, 1 ≤ σ ∧ τ < 1 ∧ p1nsHt (p1ng1Pt (σ + 1) 0) ≤ τ ∧
      (∀ y, p1nsHt y ≤ p1nsHt (p1ng1Pt (σ + 1) 0) → p1nsHt (p1nc1Sc (c' s₀) y) ≤ τ) ∧
      ∀ {U₁ : Set (S 0)}, IsOpen U₁ → s₀ ∈ U₁ → U₁ ⊆ U →
      ∀ {T : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0}, IsScSmooth U₁ T → ∀ {VT : S 0 → S2 → S2},
      (∀ s ∈ U₁, ∀ y, 399 / 400 ≤ p1nsHt y →
        p1NPre p1NLoc (ηB (T s)) (Sum.inl y) = VT s (p1nc1Sc (c' s) y)) →
      (∀ s ∈ U₁, ∀ y, p1nsHt y ≤ τ → VT s y =
        GA (l s) y (V s (p1Mob (cA (P s)) y))) →
      (∀ s ∈ U₁, ∀ y, p1nsHt y ≤ τ → p1NPre p1NLoc (ηB (T s)) (Sum.inr y) =
        GC (l s) y ((φp).symm (θ s (p1Mob (p1ttCg K1 K2 Dm (P s)) y)))) →
      P1mxLow (ηB x₀') (ηB (T s₀)) (σ + 1) →
      ∃ V₁ : Set (S 0), IsOpen V₁ ∧ s₀ ∈ V₁ ∧ V₁ ⊆ U₁ ∧
        ∃ X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0, IsScSmooth V₁ X ∧ X s₀ = x₀' ∧
        P1tc1NeckForm bf K1 K2 Dp Dm M Vw P V₁ ∧
        ∀ s ∈ V₁, X s ∈ N₂ ∧ (∀ y, p1nsHt y ≤ p1nsHt (p1ng1Pt (σ + 1) 0) →
            p1nsHt (p1nc1Sc (c' s) y) ≤ τ) ∧
          sdnl_cZ (a s) = Complex.exp (2 * Real.pi * (Dm (P s) - Dp (P s))) * sdnl_cZ (P s).1 ∧
          P1mxLow (ηB (T s)) (ηB (X s)) (σ + 1) ∧
          ∀ {V' u' : S2 → S2}, Continuous V' → Continuous u' → (∀ z, u' z ≠ -pt 2) →
            (∀ y, 399 / 400 ≤ p1nsHt y →
              p1NPre p1NLoc (ηB (X s)) (Sum.inl y) = V' (p1nc1Sc (c' s) y)) →
            (∀ y, p1NPre p1NLoc (ηB (X s)) (Sum.inr y) = u' y) →
            (∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) →
              V' (p1nc1Sc (c' s) y) = VT s (p1nc1Sc (c' s) y)) →
            P1heNcRel stdCutoff (GA (l s)) (GC (l s)) (p1Mob (cA (P s)))
              (p1Mob (p1ttCf K1 K2 Dp (P s)))
              (p1Mob (p1ttCg K1 K2 Dm (P s))) (a s) (P s).1 (c s) (c' s) (V s)
              (fun y => (φp).symm (θ s y)) V' u' := by
  have hUo := HP.isOpen
  have hs₀ := HP.mem
  obtain ⟨hΛ', hcf, hcg⟩ := p1tt_families HP.coef.k1_smooth HP.coef.k2_smooth HP.coef.dp_smooth
    HP.coef.dm_smooth
  have hκ₀ := HP.P_la s₀ hs₀
  have hPc : ContinuousOn P U := HP.P_smooth.isSc1.isSc0.continuousOn_base
  have hPat : ContinuousAt P s₀ := hPc.continuousAt (hUo.mem_nhds hs₀)
  have hc'at : ContinuousAt c' s₀ :=
    (HP.c'_smooth.isSc1.isSc0.continuousOn_base : ContinuousOn c' U).continuousAt
      (hUo.mem_nhds hs₀)
  have hP1at : ContinuousAt (fun s => (P s).1) s₀ := hPat.fst
  have haat : ContinuousAt a s₀ :=
    (HS.a_smooth.isSc1.isSc0.continuousOn_base : ContinuousOn a U).continuousAt (hUo.mem_nhds hs₀)
  -- the lower bound for `σ`
  obtain ⟨h₁, hh₁, hev1⟩ := p1nc1_ht_near_ge hcf hκ₀ (p1tt_cf_zero_at HP.P_zero)
    (show (399 / 400 : ℝ) < 1 by norm_num)
  obtain ⟨σ₁, hσ₁⟩ := p1ng1_exists_ht_gt hh₁
  have hxi : ∀ s ∈ U, ∀ y, p1NPre p1NLoc (ηA (x s)) (Sum.inr y) = (φp).symm (θ s y) :=
    fun s hs y => (p1cc_ex_pt2 _).trans (congrArg _ (HS.ghost s hs y))
  -- the points where the target maps are `g`
  obtain ⟨hg, hhg, hnear⟩ := p1ng1_ht_nhds HG.near
  have hc'0 : 0 < ‖c' s₀‖ := norm_pos_iff.2 (HP.c'_ne s₀ hs₀)
  obtain ⟨h₂, hh₂, hSc⟩ := p1he_Sc_ht_ge (m := 2 * ‖c' s₀‖) (by positivity) hhg
  obtain ⟨σ₂, hσ₂⟩ := p1ng1_exists_ht_gt (max_lt hhg hh₂)
  have hcg2 : p1Mob (p1ttCg K1 K2 Dm (P s₀)) (pt 2) = pt 2 := by
    rw [p1tc1_cg_eq]; exact p1tt_cf_zero_at HP.P_zero
  have hgn : g (p1NPre p1NLoc (ηA (x s₀)) (Sum.inr (pt 2))) ∈ (φp).source := by
    have h := hx₀u (pt 2)
    rw [hcg2, (HG.near.self_of_nhds _ (hlΛ s₀ hs₀) _).2, ← hxi s₀ hs₀] at h
    rw [← h]
    exact p1ng1_inr_source _ _
  obtain ⟨σ, hσ, hneck⟩ := p1he_neck hA hD hs1 hB hDB hGC (p1n_sigDisc_of_one hB hsB) hsB hδ0 hδ
    hW isCutoff_stdCutoff HG.g_smooth HP.coef hUo HS.a_smooth HS.x_smooth
    HP.P_smooth HP.P_bf HP.zero hs₀ (Prod.ext HP.P_zero rfl) HS.adm hN₂o hadm₂ hx₀'
    hgn one_pos (max (max 1 σ₁) σ₂)
  have hσ1 : 1 ≤ σ := ((le_max_left _ _).trans (le_max_left _ _)).trans hσ
  have hσh : h₁ ≤ p1nsHt (p1ng1Pt σ 0) := by
    rcases (((le_max_right _ _).trans (le_max_left _ _)).trans hσ).eq_or_lt with e | e
    · rw [← e]; exact hσ₁.le
    · exact hσ₁.le.trans ((p1ng1_ht_pt_lt 0 0).2 e).le
  have hgC : ∀ s ∈ U, ∀ s', σ < s' → ∀ t v, GC (l s) (p1ng1Pt s' t) v = g v :=
    fun s hs s' hs' t v => (hnear _ (((le_max_left _ _).trans_lt hσ₂).trans ((p1ng1_ht_pt_lt _ _).2
      (((le_max_right _ _).trans hσ).trans_lt hs'))) _ (hlΛ s hs) v).2
  have hgA : ∀ s ∈ U, ‖c' s‖ ≤ 2 * ‖c' s₀‖ → ∀ s', σ < s' → ∀ t v,
      GA (l s) (p1nc1Sc (c' s) (p1ng1Pt s' t)) v = g v := fun s hs hcs s' hs' t v =>
    (hnear _ (hSc _ (HP.c'_ne s hs) hcs _ (((le_max_right _ _).trans_lt hσ₂).trans
      ((p1ng1_ht_pt_lt _ _).2 (((le_max_right _ _).trans hσ).trans_lt hs')))) _ (hlΛ s hs) v).1
  set hσ' : ℝ := p1nsHt (p1ng1Pt (σ + 1) 0) with hhσ'
  have hσ'1 : hσ' < 1 := p1ng1_ht_pt_lt_one _
  -- the height `τ`
  obtain ⟨τ', hτ'1, hτ'⟩ := p1nc1_Sc_ht (m := ‖c' s₀‖ / 2) (by positivity) hσ'1
  refine ⟨σ, max τ' hσ', hσ1, max_lt hτ'1 hσ'1, le_max_right _ _,
    fun y hy => (hτ' _ (by linarith) y hy).trans (le_max_left _ _),
    fun {U₁} hU₁ hs₀₁ hU₁U {T} hTs {VT} hTV hVT hTu hlow => ?_⟩
  -- the heights of the domain maps
  obtain ⟨H₁, hH₁1, hH₁⟩ := p1ng1_exists_height (f := p1Mob (p1ttCf K1 K2 Dp (P s₀)))
    (p1nf4Mu (p1ttCf K1 K2 Dp) (P s₀)).continuous
    (fun y hy => p1tt_cf_zero_pt2 HP.P_zero hy) hσ'1
  obtain ⟨H₂, hH₂1, hH₂⟩ := p1ng1_exists_height (f := p1Mob (p1ttCg K1 K2 Dm (P s₀)))
    (p1nf4Mu (p1ttCg K1 K2 Dm) (P s₀)).continuous
    (fun y hy => p1tc1_cg_zero_pt2 HP.P_zero hy) hσ'1
  obtain ⟨b, hb⟩ := p1ng1_exists_ht_gt (max_lt hH₁1 hH₂1)
  have hev2 := p1ng1_ht_near hcf hκ₀ (H' := hσ') (H := p1nsHt (p1ng1Pt b 0))
    fun y hy => (hH₁ y hy).trans ((le_max_left _ _).trans_lt hb)
  have hev3 := p1ng1_ht_near hcg hκ₀ (H' := hσ') (H := p1nsHt (p1ng1Pt b 0))
    fun y hy => (hH₂ y hy).trans ((le_max_right _ _).trans_lt hb)
  set r : ℝ := min (glSmall (2 * b + 2)) (glSmall (2 * σ + 4)) with hr
  have hr0 : 0 < r := lt_min (glSmall_pos _) (glSmall_pos _)
  have hev4 : ∀ᶠ s in 𝓝 s₀, ‖(P s).1‖ < r ∧ ‖a s‖ < r :=
    (hP1at.norm.eventually (gt_mem_nhds (by
      change ‖(P s₀).1‖ < r; rw [HP.P_zero, norm_zero]; exact hr0))).and
      (haat.norm.eventually (gt_mem_nhds (by
        change ‖a s₀‖ < r; rw [HS.a_zero, norm_zero]; exact hr0)))
  have hev5 : ∀ᶠ s in 𝓝 s₀, ‖c' s₀‖ / 2 < ‖c' s‖ ∧ ‖c' s‖ < 2 * ‖c' s₀‖ :=
    (hc'at.norm.eventually (lt_mem_nhds (by linarith))).and
      (hc'at.norm.eventually (gt_mem_nhds (by linarith)))
  obtain ⟨V₀, hV₀, hV₀o, hs₀V₀⟩ := eventually_nhds_iff.1
    ((hPat.eventually (hev1.and (hev2.and hev3))).and (hev4.and hev5))
  set U₂ := U₁ ∩ V₀ with hU₂
  have hU₂o : IsOpen U₂ := hU₁.inter hV₀o
  have hU₂d := p1nsi_isScDomain hU₂o
  have hScτ : ∀ s ∈ V₀, ∀ y, p1nsHt y ≤ hσ' → p1nsHt (p1nc1Sc (c' s) y) ≤ max τ' hσ' :=
    fun s hs y hy => (hτ' _ (hV₀ s hs).2.2.1.le y hy).trans (le_max_left _ _)
  have hσlt : ∀ {s' : ℝ} (t : ℝ), s' < σ + 1 → p1nsHt (p1ng1Pt s' t) < hσ' := fun t h =>
    (p1ng1_ht_pt_lt t 0).2 h
  have hge : ∀ {s' : ℝ} (t : ℝ), σ < s' → h₁ ≤ p1nsHt (p1ng1Pt s' t) := fun t h =>
    hσh.trans ((p1ng1_ht_pt_lt 0 t).2 h).le
  obtain ⟨V₁, hV₁o, hs₁, hV₁U, X, hXs, hX0, hXn, hX⟩ := hneck hU₂o ⟨hs₀₁, hs₀V₀⟩
    (hTs.of_subset hU₂d inter_subset_left)
    (fun s hs s' hs' t => by
      have hsU := hU₁U hs.1
      have k1 := p1cc_ht_pt (show (0 : ℝ) ≤ s' by linarith [hs'.1]) t
      have k2 := (hσlt t hs'.2).le
      have k3 := (hV₀ s hs.2).1.1 _ (hge t hs'.1)
      refine ⟨?_, ?_⟩
      · rw [hTV s hs.1 _ k1, hVT s hs.1 _ (hScτ s hs.2 _ k2),
          hgA s hsU (hV₀ s hs.2).2.2.2.le s' hs'.1 t, HP.scale s hsU, HS.near s hsU _ k3.le]
      · rw [hTu s hs.1 _ (k2.trans (le_max_right _ _)), hgC s hsU s' hs'.1 t, hxi s hsU])
    hlow
    (fun s' hs' t => by
      have k1 := p1cc_ht_pt (show (0 : ℝ) ≤ s' by linarith) t
      have k3 := (hV₀ s₀ hs₀V₀).1.1 _ (hge t hs')
      have e : ((0 : ℂ), (P s₀).2) = P s₀ := Prod.ext HP.P_zero.symm rfl
      rw [e]
      refine ⟨?_, ?_⟩
      · rw [hx₀V _ k1, hgA s₀ hs₀ (by linarith) s' hs' t, HP.scale s₀ hs₀, HS.near s₀ hs₀ _ k3.le]
      · rw [hx₀u, hgC s₀ hs₀ s' hs' t, hxi s₀ hs₀])
  refine ⟨V₁, hV₁o, hs₁, fun s hs => (hV₁U hs).2.1, X, hXs, hX0, hXn, fun s hs => ?_⟩
  have hsU := (hV₁U hs).1
  have hs1' := (hV₁U hs).2.1
  have hs0 := (hV₁U hs).2.2
  obtain ⟨x1, -, x3, x4, x5, x6, x7⟩ := hX s hs
  obtain ⟨⟨k1, k2, k3⟩, ⟨k4, k5⟩, -, k6⟩ := hV₀ s hs0
  refine ⟨x1, hScτ s hs0, x4, x5, fun {V' u'} hV'c hu'c hu'ne hXV hXu hV'T => ?_⟩
  have hθc : Continuous fun y => (φp).symm (θ s y) := by
    have := (p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD (x s)).1).comp continuous_inr
    exact this.congr fun y => hxi s hsU y
  refine p1he_ncrel isCutoff_stdCutoff (p1he_continuous_slice (HG.main_smooth _ (hlΛ s hsU)))
    (p1he_continuous_slice (HG.ghost_smooth _ (hlΛ s hsU)))
    (p1mx_continuous_mob _) (p1mx_continuous_mob _)
    (HS.cont s hsU) hθc hV'c hu'c (fun z => p1ng_symm_ne _) hu'ne hσ1
    (fun s' t hs' v => hgA s hsU k6.le s' hs' t v) (fun s' t hs' v => hgC s hsU s' hs' t v)
    (HP.scale s hsU)
    (HS.near s hsU) (hxi s hsU) hXV hXu (fun y hy => (k1 y (hσh.trans hy.le)).le)
    (fun y hy => (hV'T y hy).trans (hVT s hs1' _ (hScτ s hs0 _ hy.le)))
    (fun y hy => ?_) x6 x7 (fun y hy => k2 y hy.le) (fun y hy => k3 y hy.le) (fun h => ?_)
    fun h z => p1tt_conj x3 (fun e => h ((HP.zero s hsU).2 e)) h x4 z
  · rw [← hXu, ← hTu s hs1' y (hy.le.trans (le_max_right _ _))]
    exact congrArg (fun v : E2 => p1NLoc.ex ⟨pt 2, v⟩) (x5 y hy).2
  · have h' : (P s).1 ≠ 0 := fun e => h ((HP.zero s hsU).2 e)
    have g1 := lt_glLength h (k5.trans_le (min_le_left _ _))
    have g2 := lt_glLength h' (k4.trans_le (min_le_right _ _))
    exact ⟨h', by linarith, by linarith⟩

end Core

/-! ## 2. The lift to a chart with one node -/

section Lift

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {g : S2 → S2} {GA GC : Q → S2 → S2 → S2} {Λq : Set Q} (HG : P1heNear g GA GC Λq)
  {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {V : S 0 → S2 → S2} {θ : S 0 → S2 → E2}
  {a c : S 0 → ℂ} {l : S 0 → Q} {P : S 0 → ℂ × W} {bf K1 K2 Dp Dm : ℂ × W → ℂ} {M : ℝ} {Vw : Set W}
  {Λ : Set (ℂ × W)} {cA : ℂ × W → p1Conf3}

section ToN

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGC : GlueCharts B)
  (hsB : ∀ j, B.s0 j = 1)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw)

local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "ηB" => p1NEta hB δ h0 hmono hDB

set_option maxHeartbeats 1000000 in
-- the far part and the neck step are combined
include hG hs1 hGC hsB hδ0 hδ hW HG in
/-- **The lift to a chart with one node.** -/
theorem p1he_toN {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0}
    (HS : P1ncSrc hA δ h0 hmono hD U s₀ V θ a c x)
    (HP : P1ncPar U s₀ a c (fun _ => 1) P bf K1 K2 Dp Dm M Vw Λ cA)
    (hls : IsScSmooth (F := ScBanach.const Q) U l) (hlΛ : ∀ s ∈ U, l s ∈ Λq)
    (hz1 : ∀ s ∈ U, GA (l s) (pt 1) (V s (p1Mob (cA (P s)) (pt 1))) = pt 1)
    {N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηB x) ζ)
    {x₀' : (p1NEuSc hB δ h0 hmono hDB) 0} (hx₀' : x₀' ∈ N₂)
    (hx₀V : ∀ y, p1NPre p1NLoc (ηB x₀') (Sum.inl y) = GA (l s₀) y (V s₀ (p1Mob (cA (P s₀)) y)))
    (hx₀u : ∀ y, p1NPre p1NLoc (ηB x₀') (Sum.inr y) =
      GC (l s₀) y ((φp).symm (θ s₀ (p1Mob (p1ttCg K1 K2 Dm (P s₀)) y)))) :
    ∃ V₁ : Set (S 0), IsOpen V₁ ∧ s₀ ∈ V₁ ∧ V₁ ⊆ U ∧
      ∃ X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0, IsScSmooth V₁ X ∧ X s₀ = x₀' ∧
        P1tc1NeckForm bf K1 K2 Dp Dm M Vw P V₁ ∧
        ∀ s ∈ V₁, X s ∈ N₂ ∧
          sdnl_cZ (a s) = Complex.exp (2 * Real.pi * (Dm (P s) - Dp (P s))) * sdnl_cZ (P s).1 ∧
          P1heNcRel stdCutoff (GA (l s)) (GC (l s)) (p1Mob (cA (P s)))
            (p1Mob (p1ttCf K1 K2 Dp (P s)))
            (p1Mob (p1ttCg K1 K2 Dm (P s))) (a s) (P s).1 (c s) 1 (V s)
            (fun y => (φp).symm (θ s y)) (fun y => p1NPre p1NLoc (ηB (X s)) (Sum.inl y))
            (fun y => p1NPre p1NLoc (ηB (X s)) (Sum.inr y)) := by
  obtain ⟨hΛ', -, hcg⟩ := p1tt_families HP.coef.k1_smooth HP.coef.k2_smooth HP.coef.dp_smooth
    HP.coef.dm_smooth
  have hs₀ := HP.mem
  obtain ⟨σ, τ, hσ1, hτ1, hστ, -, hcore⟩ := p1he_nccore hA hD hs1 hB hDB hGC
    hsB hδ0 hδ hW HG HS HP hlΛ hN₂o hadm₂ hx₀' (fun y _ => by rw [p1nc1Sc_one]; exact hx₀V y) hx₀u
  -- the families over the product of the parameter spaces
  have hUo := HP.isOpen
  have hUd := p1nsi_isScDomain hUo
  set κf : S 0 → (ℂ × W) × Q := fun s => (P s, l s) with hκf
  have hκs : IsScSmooth (F := ScBanach.const ((ℂ × W) × Q)) U κf := HP.P_smooth.scPair hUd hls
  set La : Set ((ℂ × W) × Q) := p1ttLa K1 K2 ×ˢ Λq with hLa
  have hLao : IsOpen La := hΛ'.prod HG.isOpen
  have hκL : κf s₀ ∈ La := ⟨HP.P_la s₀ hs₀, hlΛ s₀ hs₀⟩
  have hcg' : ∀ κ ∈ La, ContMDiffAt 𝓘(ℝ, (ℂ × W) × Q) p1I3 ∞
      (fun q : (ℂ × W) × Q => p1ttCg K1 K2 Dm q.1) κ := fun κ hκ' => p1he_smooth_fst (hcg _ hκ'.1)
  have hxi : ∀ y, p1NPre p1NLoc (ηA (x s₀)) (Sum.inr y) = (φp).symm (θ s₀ y) :=
    fun y => (p1cc_ex_pt2 _).trans (congrArg _ (HS.ghost s₀ hs₀ y))
  -- the extension of the reading on the second sphere
  obtain ⟨O, Ge, hOo, hO₀, hGe, hOG⟩ := p1he_exists_ext hLao
    (Gg := fun q : (ℂ × W) × Q => GC q.2)
    (fun κ hκ' y w => p1he_smooth_snd (HG.ghost_smooth _ hκ'.2 y w)) hκL
    (θ := fun y => φp (p1NPre p1NLoc (ηA (x s₀))
      (Sum.inr (p1Mob (p1ttCg K1 K2 Dm (κf s₀).1) y))))
    ((p1he_continuous_ghost hA δ h0 hmono hD (x s₀)).comp
      (p1nf4Mu (p1ttCg K1 K2 Dm) (P s₀)).continuous)
    (fun y => by
      rw [(φp).left_inv (p1ng1_inr_source _ _), hxi]
      exact (hx₀u y) ▸ p1ng1_inr_source _ _)
  have hxat : ContinuousAt x s₀ :=
    (HS.x_smooth.isSc1.isSc0.continuousOn_base : ContinuousOn x U).continuousAt
      (hUo.mem_nhds hs₀)
  have hκat : ContinuousAt κf s₀ :=
    (hκs.isSc1.isSc0.continuousOn_base : ContinuousOn κf U).continuousAt (hUo.mem_nhds hs₀)
  obtain ⟨U'', hU''s, hU''o, hsU''⟩ := mem_nhds_iff.1 ((hκat.prodMk hxat).eventually
    (p1he_near_O hA δ h0 hmono hD (fun j => (hs1 j).ge) hcg' hκL hOo hO₀))
  set U' := U ∩ U'' with hU'
  have hU'o : IsOpen U' := hUo.inter hU''o
  have hsU' : s₀ ∈ U' := ⟨hs₀, hsU''⟩
  have hU'O : ∀ s ∈ U', ∀ y, (κf s, y, θ s (p1Mob (p1ttCg K1 K2 Dm (P s)) y)) ∈ O :=
    fun s hs y => by
      have h : (κf s, y, φp (p1NPre p1NLoc (ηA (x s))
        (Sum.inr (p1Mob (p1ttCg K1 K2 Dm (P s)) y)))) ∈ O := hU''s hs.2 y
      rwa [p1ng1_loc_inr, HS.ghost s hs.1] at h
  obtain ⟨V₁, hV₁o, hs₁, hV₁U, F, hFs, hF⟩ := p1he_ncfar
    (cf := fun q : (ℂ × W) × Q => cA q.1) (cg := fun q : (ℂ × W) × Q => p1ttCg K1 K2 Dm q.1)
    (gf := fun q : (ℂ × W) × Q => GA q.2) (Gf := Ge) (Λ := Λ ×ˢ Λq) (κf := κf) hG hs1 hB hsB hDB
    (HP.Λ_open.prod HG.isOpen) hLao (fun κ hκ' => p1he_smooth_fst (HP.cA_smooth _ hκ'.1)) hcg'
    (fun κ hκ' y w => p1he_smooth_snd (HG.main_smooth _ hκ'.2 y w)) (fun κ _ y v => hGe (κ, y, v))
    HS.far hκs ⟨HP.P_mem s₀ hs₀, hlΛ s₀ hs₀⟩ hκL
    HP.cA_iff (fun y hy => p1tc1_cg_zero_pt2 HP.P_zero hy)
    (fun y => by
      have h : GA (l s₀) y (V s₀ (p1Mob (cA (P s₀)) y)) ∈ p1NLocImg y := by
        rw [← hx₀V]; exact p1NLocEx_mem_img _ _
      exact h) hz1 (τ := max τ (19 / 20))
    (max_lt hτ1 (by norm_num)) (le_max_right _ _)
  have hUo₁ : IsOpen (V₁ ∩ U') := hV₁o.inter hU'o
  have hlt : max τ (19 / 20) < (1 + max τ (19 / 20)) / 2 := by
    have : max τ (19 / 20) < 1 := max_lt hτ1 (by norm_num)
    linarith
  have hFu : ∀ s ∈ V₁ ∩ U', ∀ y, p1nsHt y ≤ τ → p1NPre p1NLoc (ηB (F s)) (Sum.inr y) =
      GC (l s) y ((φp).symm (θ s (p1Mob (p1ttCg K1 K2 Dm (P s)) y))) := fun s hs y hy => by
    obtain ⟨-, o2, o3⟩ := hOG _ (hU'O s hs.2 y)
    change p1NLoc.ex ⟨pt 2, ηB (F s) (Sum.inr y)⟩ = _
    rw [(hF s hs.1).2.2 y, p1ccHi_one hlt (hy.trans (le_max_left _ _)), one_smul, p1cc_ex_pt2]
    exact (congrArg (φp).symm o3).trans ((φp).left_inv o2)
  obtain ⟨V₂, hV₂o, hs₂, hV₂U, X, hXs, hX0, hXn, hX⟩ := hcore hUo₁ ⟨hs₁, hsU'⟩
    (fun s hs => hV₁U hs.1) (T := F) (hFs.of_subset (p1nsi_isScDomain hUo₁) inter_subset_left)
    (VT := fun s y => p1NPre p1NLoc (ηB (F s)) (Sum.inl y))
    (fun s _ y _ => by rw [p1nc1Sc_one])
    (fun s hs y hy => (hF s hs.1).2.1 y (hy.trans (le_max_left _ _))) hFu
    (fun y hy => by
      have hy' := hy.le.trans hστ
      exact ⟨p1ng1_ex_inj y (((hF s₀ hs₁).2.1 y (hy'.trans (le_max_left _ _))).trans
          (hx₀V y).symm),
        p1ng1_ex_inj (pt 2) ((hFu s₀ ⟨hs₁, hsU'⟩ y hy').trans (hx₀u y).symm)⟩)
  refine ⟨V₂, hV₂o, hs₂, fun s hs => hV₁U (hV₂U hs).1, X, hXs, hX0, hXn, fun s hs => ?_⟩
  obtain ⟨x1, -, x3, x4, x5⟩ := hX s hs
  have hc := p1ng1_continuous_pre (p1NEta_spec hB δ h0 hmono hDB (X s)).1
  refine ⟨x1, x3, x5 (hc.comp continuous_inl) (hc.comp continuous_inr)
    (fun z => (p1cc_ex_pt2 _).trans_ne (p1ng_symm_ne _)) (fun y _ => by rw [p1nc1Sc_one])
    (fun y => rfl) fun y hy => ?_⟩
  rw [p1nc1Sc_one]
  exact congrArg (fun v : E2 => p1NLoc.ex ⟨y, v⟩) (x4 y hy).1

end ToN

end Lift

end GWMemoir
