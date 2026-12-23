import GWMemoir.P1He6
import GWMemoir.P1CCa13

/-!
# The corner charts near two nodes: the new section away from the nodes, for target maps
depending on a parameter and on the point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56) and
Lemmas 3.14–3.17 (the transitions between charts of the same type), for the corner charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])`, near a stable map on the chain `A – B – C`.

* `P1heCcNear`: families of target maps `G_A`, `G_B`, `G_C` on the three spheres, equal to one map
  `g₁` near the node `A ∼ B` and to one map `g₂` near the node `B ∼ C`;
* **`p1he_ccfar`**: the statement of `GWMemoir.p1cc_far` for such families.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- **The families of target maps on the chain `A – B – C`**: smooth in the parameter, the point
and the value, for the parameters in the open set `Λ`; equal to the smooth map `g₁` near the node
`A ∼ B` (the points `e₂` of `A` and `e₂` of `B`) and to the smooth map `g₂` near the node `B ∼ C`
(the points `−e₂` of `B` and `e₂` of `C`). -/
structure P1heCcNear {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (g₁ g₂ : S2 → S2)
    (GA GB GC : Q → S2 → S2 → S2) (Λ : Set Q) : Prop where
  g₁_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g₁
  g₂_smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g₂
  isOpen : IsOpen Λ
  A_smooth : ∀ κ ∈ Λ, ∀ y w, ContMDiffAt (𝓘(ℝ, Q).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
    (fun q : Q × S2 × S2 => GA q.1 q.2.1 q.2.2) (κ, y, w)
  B_smooth : ∀ κ ∈ Λ, ∀ y w, ContMDiffAt (𝓘(ℝ, Q).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
    (fun q : Q × S2 × S2 => GB q.1 q.2.1 q.2.2) (κ, y, w)
  C_smooth : ∀ κ ∈ Λ, ∀ y w, ContMDiffAt (𝓘(ℝ, Q).prod (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
    (fun q : Q × S2 × S2 => GC q.1 q.2.1 q.2.2) (κ, y, w)
  near₁ : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ κ ∈ Λ, ∀ w, GA κ y w = g₁ w ∧ GB κ y w = g₁ w
  near₂ : ∀ᶠ y in 𝓝 (pt 2 : S2), ∀ κ ∈ Λ, ∀ w, GB κ (gwIso_R y) w = g₂ w ∧ GC κ y w = g₂ w

/-- **The map of a point `T` near the nodes**: `exp(η_T) = G_y ∘ exp(η_x) ∘ (D_A ⊔ D_B ⊔ D_C)` at
the points `y` of height `≤ τ`, and `≥ −τ` on `B`. -/
structure P1heCcFar {C : NTChart chain3 ntCentre3} (GA GB GC : S2 → S2 → S2) (DA DB DC : S2 → S2)
    (τ : ℝ) (x T : (ntEuSc C) 0) : Prop where
  A : ∀ y, p1nsHt y ≤ τ → p1ccUx T (NTSph.comp chain3.k 0 y) =
    GA y (p1ccUx x (NTSph.comp chain3.k 0 (DA y)))
  B : ∀ y, p1nsHt y ≤ τ → -τ ≤ p1nsHt y → p1ccUx T (NTSph.comp chain3.k 1 y) =
    GB y (p1ccUx x (NTSph.comp chain3.k 1 (DB y)))
  C : ∀ y, p1nsHt y ≤ τ → p1ccUx T (NTSph.comp chain3.k 2 y) =
    GC y (p1ccUx x (NTSph.comp chain3.k 2 (DC y)))

/-- For one map `g` this is `P1ccFar`. -/
theorem p1he_ccFar_const {C : NTChart chain3 ntCentre3} {g DA DB DC : S2 → S2} {τ : ℝ}
    {x T : (ntEuSc C) 0} : P1heCcFar (fun _ => g) (fun _ => g) (fun _ => g) DA DB DC τ x T ↔
      P1ccFar g DA DB DC τ x T :=
  ⟨fun h => ⟨h.A, h.B, h.C⟩, fun h => ⟨h.A, h.B, h.C⟩⟩

/-- **The readings on the ghost spheres, for the parameters and sections near a given one.** -/
theorem p1he_cc_near_O {C : NTChart chain3 ntCentre3} {Pa : Type} [NormedAddCommGroup Pa]
    [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa] {v : Fin (chain3.k + 1)} (hv : v ≠ 0) {Λ : Set Pa}
    {cg : Pa → p1Conf3} (hcg : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cg κ) {κ₀ : Pa} (hκ₀ : κ₀ ∈ Λ)
    {x₀ : (ntEuSc C) 0} {O : Set (Pa × S2 × E2)} (hO : IsOpen O)
    (h : ∀ y, (κ₀, y, ntocEta C x₀ (NTSph.comp chain3.k v (p1Mob (cg κ₀) y))) ∈ O) :
    ∀ᶠ p : Pa × (ntEuSc C) 0 in 𝓝 (κ₀, x₀), ∀ y,
      (p.1, y, ntocEta C p.2 (NTSph.comp chain3.k v (p1Mob (cg p.1) y))) ∈ O := by
  have hc : Continuous fun y => (ntocEta C x₀ (NTSph.comp chain3.k v y) : E2) :=
    p1cs_continuous_ghost (ntocEta_spec C x₀).1 hv
  have key : ∀ᶠ p : Pa × (ntEuSc C) 0 in 𝓝 (κ₀, x₀), ∀ y ∈ (univ : Set S2),
      (p.1, y, (ntocEta C p.2 (NTSph.comp chain3.k v (p1Mob (cg p.1) y)) : E2)) ∈ O := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y₀ _ => ?_
    have hM : ContinuousAt (fun z : (Pa × (ntEuSc C) 0) × S2 => p1Mob (cg z.1.1) z.2)
        ((κ₀, x₀), y₀) :=
      ContinuousAt.comp (g := fun q : Pa × S2 => p1Mob (cg q.1) q.2)
        (f := fun z : (Pa × (ntEuSc C) 0) × S2 => (z.1.1, z.2))
        (contMDiffAt_p1nf4Mu hcg hκ₀ y₀).continuousAt
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousAt
    have hθ : ContinuousAt (fun z : (Pa × (ntEuSc C) 0) × S2 =>
        (ntocEta C z.1.2 (NTSph.comp chain3.k v (p1Mob (cg z.1.1) z.2)) : E2)) ((κ₀, x₀), y₀) := by
      refine Metric.continuousAt_iff'.2 fun ε hε => ?_
      have e1 := (hc.continuousAt (x := p1Mob (cg κ₀) y₀)).comp
        (f := fun z : (Pa × (ntEuSc C) 0) × S2 => p1Mob (cg z.1.1) z.2)
        (x := ((κ₀, x₀), y₀)) hM
      have e2 := Metric.continuousAt_iff'.1 e1 (ε / 2) (half_pos hε)
      have e3 : ∀ᶠ z : (Pa × (ntEuSc C) 0) × S2 in 𝓝 ((κ₀, x₀), y₀), _ :=
        ((continuous_snd.comp continuous_fst).tendsto ((κ₀, x₀), y₀)).eventually
          (p1cc_ghost_near x₀ (half_pos hε))
      filter_upwards [e2, e3] with z h2 h3
      have h4 := h3 v hv (p1Mob (cg z.1.1) z.2)
      rw [← dist_eq_norm] at h4
      exact (dist_triangle _ _ _).trans_lt (by
        have := add_lt_add h4 h2
        rwa [add_halves] at this)
    exact ((((continuous_fst.comp continuous_fst).continuousAt).prodMk
      (continuous_snd.continuousAt.prodMk hθ))).eventually (hO.mem_nhds (h y₀))
  filter_upwards [key] with p hp y using hp y (mem_univ y)

section Far

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (hs1 : ∀ j, C.A.s0 j = 1)
  {AB : ℂ × ℂ} {K1 K2 Dp Dm : ℂ × p1ccPar → ℂ} {M : ℝ} {Vw : Set p1ccPar}
  {L1 L2 Ep Em : ℂ × p1ccPar → ℂ} {M' : ℝ} {Vw' : Set p1ccPar} {N : Set (ℂ × p1ccPar)}
  (H : P1ccNd AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N)
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

set_option maxHeartbeats 3200000 in
-- the three parts of the new section on the chain are assembled in one statement
include hσ hs1 H in
/-- **The new section away from the nodes**, sc-smooth along `s ↦ (q(s), l(s), x(s))`, for target
maps `G_{l(s),y}` on the three spheres. -/
theorem p1he_ccfar {g₁ g₂ : S2 → S2} {GA GB GC : Q → S2 → S2 → S2} {Λ : Set Q}
    (HG : P1heCcNear g₁ g₂ GA GB GC Λ)
    {S : ScBanach} {U : Set (S 0)} (hUo : IsOpen U) {x : S 0 → (ntEuSc C) 0}
    (hxs : IsScSmooth U x) {q : S 0 → ℂ × p1ccPar}
    (hqs : IsScSmooth (F := ScBanach.const (ℂ × p1ccPar)) U q) (hqN : ∀ s ∈ U, q s ∈ N)
    {l : S 0 → Q} (hls : IsScSmooth (F := ScBanach.const Q) U l)
    {s₀ : S 0} (hs₀ : s₀ ∈ U) (hq₀ : q s₀ = ((0 : ℂ), ((0 : ℂ), AB))) (hl₀ : l s₀ ∈ Λ)
    (hsB : ∀ y, GB (l s₀) y (p1ccUx (x s₀) (NTSph.comp chain3.k 1 y)) ∈ (φp).source)
    (hsC : ∀ y, GC (l s₀) y (p1ccUx (x s₀) (NTSph.comp chain3.k 2 y)) ∈ (φp).source)
    {x₀' : (ntEuSc C) 0} (hrel : ∀ y, p1ccUx x₀' (NTSph.comp chain3.k 0 y) =
      GA (l s₀) y (p1ccUx (x s₀) (NTSph.comp chain3.k 0 (p1Mob (p1ttCf K1 K2 Dp (q s₀)) y))))
    (hz0 : ∀ s ∈ U, GA (l s) (pt 0) (p1ccUx (x s) (NTSph.comp chain3.k 0
      (p1Mob (p1ttCf K1 K2 Dp (q s)) (pt 0)))) = pt 0)
    (hz1 : ∀ s ∈ U, GA (l s) (pt 1) (p1ccUx (x s) (NTSph.comp chain3.k 0
      (p1Mob (p1ttCf K1 K2 Dp (q s)) (pt 1)))) = pt 1)
    {τ : ℝ} (hτ : τ < 1) :
    ∃ V : Set (S 0), IsOpen V ∧ s₀ ∈ V ∧ V ⊆ U ∧ ∃ T : S 0 → (ntEuSc C) 0, IsScSmooth V T ∧
      ∀ s ∈ V, l s ∈ Λ ∧ P1heCcFar (GA (l s)) (GB (l s)) (GC (l s)) (p1Mob (p1ttCf K1 K2 Dp (q s)))
        (p1Mob (p1ttCg K1 K2 Dm (q s))) (p1Mob (p1ttCg L1 L2 Em (p1ccSw (q s)))) τ (x s) (T s) := by
  have hN₀ : q s₀ ∈ N := hqN s₀ hs₀
  have hqc : ContinuousOn q U := hqs.isSc1.isSc0.continuousOn_base
  have hxc : ContinuousOn x U := hxs.isSc1.isSc0.continuousOn_base
  have hUd : IsScDomain S U := p1nsi_isScDomain hUo
  obtain ⟨hΛo, hcf, hcg⟩ := p1tt_families H.co1.k1_smooth H.co1.k2_smooth H.co1.dp_smooth
    H.co1.dm_smooth
  obtain ⟨hΛo', hcf', hcg'⟩ := p1tt_families H.co2.k1_smooth H.co2.k2_smooth H.co2.dp_smooth
    H.co2.dm_smooth
  have hswc := p1ccSw_contDiff.continuous
  have hsw : ∀ κ, ContMDiffAt 𝓘(ℝ, ℂ × p1ccPar) 𝓘(ℝ, ℂ × p1ccPar) ∞ p1ccSw κ := fun κ =>
    p1ccSw_contDiff.contMDiff.contMDiffAt
  -- the families over the product of the parameter spaces
  set cA : (ℂ × p1ccPar) × Q → p1Conf3 := fun κ => p1ttCf K1 K2 Dp κ.1 with hcA
  set cB : (ℂ × p1ccPar) × Q → p1Conf3 := fun κ => p1ttCg K1 K2 Dm κ.1 with hcB
  set cC : (ℂ × p1ccPar) × Q → p1Conf3 := fun κ => p1ttCg L1 L2 Em (p1ccSw κ.1) with hcC
  set La : Set ((ℂ × p1ccPar) × Q) := (p1ttLa K1 K2 ∩ p1ccSw ⁻¹' p1ttLa L1 L2) ×ˢ Λ with hLa
  have hLao : IsOpen La := (hΛo.inter (hΛo'.preimage hswc)).prod HG.isOpen
  have hcA' : ∀ κ ∈ La, ContMDiffAt 𝓘(ℝ, (ℂ × p1ccPar) × Q) p1I3 ∞ cA κ := fun κ hκ =>
    p1he_smooth_fst (hcf _ hκ.1.1)
  have hcB' : ∀ κ ∈ La, ContMDiffAt 𝓘(ℝ, (ℂ × p1ccPar) × Q) p1I3 ∞ cB κ := fun κ hκ =>
    p1he_smooth_fst (hcg _ hκ.1.1)
  have hcCs : ∀ κ ∈ La, ContMDiffAt 𝓘(ℝ, (ℂ × p1ccPar) × Q) p1I3 ∞ cC κ := fun κ hκ =>
    p1he_smooth_fst (cf := fun κ => p1ttCg L1 L2 Em (p1ccSw κ))
      (ContMDiffAt.comp κ.1 (hcg' _ hκ.1.2) (hsw κ.1))
  have hgA : ∀ κ ∈ La, ∀ y w, ContMDiffAt (𝓘(ℝ, (ℂ × p1ccPar) × Q).prod
      (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun p : ((ℂ × p1ccPar) × Q) × S2 × S2 => GA p.1.2 p.2.1 p.2.2) (κ, y, w) :=
    fun κ hκ y w => p1he_smooth_snd (HG.A_smooth _ hκ.2 y w)
  have hgB : ∀ κ ∈ La, ∀ y w, ContMDiffAt (𝓘(ℝ, (ℂ × p1ccPar) × Q).prod
      (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun p : ((ℂ × p1ccPar) × Q) × S2 × S2 => GB p.1.2 p.2.1 p.2.2) (κ, y, w) :=
    fun κ hκ y w => p1he_smooth_snd (HG.B_smooth _ hκ.2 y w)
  have hgC : ∀ κ ∈ La, ∀ y w, ContMDiffAt (𝓘(ℝ, (ℂ × p1ccPar) × Q).prod
      (𝓘(ℝ, E2).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun p : ((ℂ × p1ccPar) × Q) × S2 × S2 => GC p.1.2 p.2.1 p.2.2) (κ, y, w) :=
    fun κ hκ y w => p1he_smooth_snd (HG.C_smooth _ hκ.2 y w)
  have hlc : ContinuousOn l U := hls.isSc1.isSc0.continuousOn_base
  set κf : S 0 → (ℂ × p1ccPar) × Q := fun s => (q s, l s) with hκf
  have hκc : ContinuousOn κf U := hqc.prodMk hlc
  have hκs : IsScSmooth (F := ScBanach.const ((ℂ × p1ccPar) × Q)) U κf := hqs.scPair hUd hls
  have hκL : κf s₀ ∈ La := ⟨⟨H.la1 _ hN₀, H.la2 _ hN₀⟩, hl₀⟩
  have h0 : (q s₀).1 = 0 := by rw [hq₀]
  have h00 : sdnl_cZ (q s₀).1 * sdnl_cZ (q s₀).2.1 = 0 := by rw [h0, sdnl_cZ_zero, zero_mul]
  -- the heights
  set τ₁ : ℝ := max τ (19 / 20) with hτ₁
  have hτ₁1 : τ₁ < 1 := max_lt hτ (by norm_num)
  have hτ₁2 : 19 / 20 ≤ τ₁ := le_max_right _ _
  obtain ⟨τ₂, h12, hτ₂⟩ := exists_between hτ₁1
  have hfix : p1Mob (cA (κf s₀)) (pt 2) = pt 2 := p1tt_cf_zero_at h0
  obtain ⟨H₁, hH₁1, hH₁⟩ := p1ng1_exists_height (f := p1Mob (cA (κf s₀)))
    (p1nf4Mu cA (κf s₀)).continuous (fun y hy => p1tt_cf_zero_pt2 h0 hy) hτ₂
  have hcO : ∀ v : (ntEuSc C) 0, Continuous (p1NPre p1NLoc (p1ccEt1 C (p1ccOA hσ 0 v))) := fun v =>
    p1ng1_continuous_pre (p1NEta_spec _ _ _ _ (p1ccD1 C) _).1
  obtain ⟨m, hm, Hm, hHm1, hmar⟩ := p1he_margin (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C)
    (cf := cA) (κ := κf s₀) (g := GA (l s₀)) (V := fun y => p1NPre p1NLoc
      (p1ccEt1 C (p1ccOA hσ 0 (x s₀))) (Sum.inl y))
    (p1he_continuous_slice (HG.A_smooth _ hl₀)) hfix ((hcO _).comp continuous_inl)
    (by
      intro e
      change p1NLoc.ex ⟨pt 2, _⟩ = _ at e
      rw [p1cc_ex_pt2] at e
      exact p1ng_symm_ne _ e)
    (fun y => by
      have e : GA (l s₀) y (p1NPre p1NLoc (p1ccEt1 C (p1ccOA hσ 0 (x s₀)))
          (Sum.inl (p1Mob (cA (κf s₀)) y))) =
          p1NLoc.ex ⟨y, p1ccEt1 C (p1ccOA hσ 0 x₀') (Sum.inl y)⟩ := by
        rw [p1ccUx_OA_inl]
        exact (hrel y).symm.trans (p1ccUx_OA_inl hσ x₀' y).symm
      rw [e]
      exact p1NLocEx_mem_img _ _)
  obtain ⟨Hh, hHh, hHh1⟩ := exists_between (show max (max H₁ τ₂) (max (4 / 5) Hm) < 1 from
    max_lt (max_lt hH₁1 hτ₂) (max_lt (by norm_num) hHm1))
  have hHh2 : H₁ < Hh := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hHh
  have hHh3 : τ₂ < Hh := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hHh
  have hHh4 : 4 / 5 < Hh := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hHh
  have hHh5 : Hm < Hh := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hHh
  obtain ⟨Hi, hHi, hHi1⟩ := exists_between hHh1
  set χ := p1ccHi τ₁ τ₂ with hχ
  have hχn : ∀ᶠ y in 𝓝 (pt 2), χ y = 0 := p1ccHi_near h12 hτ₂
  have hχ1 : ∀ y, p1nsHt y ≤ τ₁ → χ y = 1 := fun y hy => p1ccHi_one h12 hy
  have hχH : ∀ y, χ y ≠ 0 → p1nsHt y ≤ τ₂ := fun y hy => p1ccHi_ht h12 hy
  -- the part on `A`
  obtain ⟨As⟩ := ncM_sectionAtlas
  obtain ⟨GD⟩ := exists_glueData (E := E3) sphere3_chartsOnto (p1nsCst E3 As) rfl
  have hOAs : IsScSmooth U fun s => p1ccOA hσ 0 (x s) :=
    IsScSmooth.comp hUd (isScDomain_univ _) ((p1ccOA hσ).isScSmooth (isScDomain_univ _)) hxs
      (mapsTo_univ _ _)
  have hidB : ∀ y, p1nf4Mu cB (κf s₀) y = y := fun y => H.base_B hN₀ h0 y
  have hidC : ∀ y, p1nf4Mu cC (κf s₀) y = y := fun y => H.base_C hN₀ h00 y
  obtain ⟨V₁, hV₁o, hs₁, hV₁U, T₁, hT₁s, hT₁⟩ := p1he_far (cf := cA) (cg := cB)
    (gf := fun κ => GA κ.2) (Gf := fun _ _ _ => 0) (p1csA1_isStdNeck C) C.δ C.h0 C.hmono (p1ccD1 C)
    (p1csA1_glueCharts C) (p1cc_s0A1 hs1) (p1csA1_isStdNeck C) (p1cc_s0A1 hs1) (p1ccD1 C) As C.δ
    C.h0 C.hmono hLao hLao hcA' hcB' hHh1 hHh4.le GD hgA (fun _ _ _ _ => contMDiffAt_const) hm hUo
    hκc hκs hOAs.isSc1.isSc0.continuousOn_base hOAs hs₀ hκL hκL
    (hmar Hh hHh5.le hHh1 _ (fun _ _ => rfl) rfl) (H' := τ₂) χ hχn
    (fun y hy => hχ1 y (hy.le.trans hτ₁2)) hχH (fun y hy => (hH₁ y hy).trans hHh2)
    (fun y hy => by rw [hidB]; exact hy.trans_lt hHh3) (fun s _ => hcO _)
    (fun s hs => by
      refine Eq.trans ?_ (hz1 s hs)
      exact congrArg (GA (l s) (pt 1)) (p1ccUx_OA_inl hσ (x s) _))
  -- the parts on `B` and `C`
  obtain ⟨XB, hXB⟩ := p1cc_exists_inB C As hHi hHi1
  obtain ⟨XC, hXC⟩ := p1cc_exists_inC C As hHi hHi1
  obtain ⟨YB, hYB⟩ := p1cc_exists_outB (C := C) As hs1 χ hχn
  obtain ⟨YC, hYC⟩ := p1cc_exists_outC (C := C) As χ hχn
  -- the extensions of the readings on `B` and `C`
  obtain ⟨OB, EB, hOBo, hOB₀, hEB, hOB⟩ := p1he_exists_ext hLao
    (Gg := fun κ => GB κ.2) hgB hκL
    (θ := fun y => ntocEta C (x s₀) (NTSph.comp chain3.k 1 (p1Mob (cB (κf s₀)) y)))
    ((p1cs_continuous_ghost (ntocEta_spec C _).1 (v := 1) (by decide)).comp
      (p1mx_continuous_mob _))
    (fun y => by
      rw [show p1Mob (cB (κf s₀)) y = y from hidB y, ← p1ccUx_gh (x s₀) (by decide)]
      exact hsB y)
  obtain ⟨OC, EC, hOCo, hOC₀, hEC, hOC⟩ := p1he_exists_ext hLao
    (Gg := fun κ => GC κ.2) hgC hκL
    (θ := fun y => ntocEta C (x s₀) (NTSph.comp chain3.k 2 (p1Mob (cC (κf s₀)) y)))
    ((p1cs_continuous_ghost (ntocEta_spec C _).1 (v := 2) (by decide)).comp
      (p1mx_continuous_mob _))
    (fun y => by
      rw [show p1Mob (cC (κf s₀)) y = y from hidC y, ← p1ccUx_gh (x s₀) (by decide)]
      exact hsC y)
  obtain ⟨V₂, hV₂o, hs₂, hV₂U, WB, hWBs, hWB⟩ := p1he_moved As C.δ C.h0 C.hmono hLao hcB'
    (XB.comp (p1ccIn C)) YB (Gf := EB) (fun κ _ y v => hEB (κ, y, v)) hUo hκc hκs hxs hs₀ hκL
  obtain ⟨V₃, hV₃o, hs₃, hV₃U, WC, hWCs, hWC⟩ := p1he_moved As C.δ C.h0 C.hmono hLao hcCs
    (XC.comp (p1ccIn C)) YC (Gf := EC) (fun κ _ y v => hEC (κ, y, v)) hUo hκc hκs hxs hs₀ hκL
  -- the open conditions
  have hqat : ContinuousAt κf s₀ := hκc.continuousAt (hUo.mem_nhds hs₀)
  have hxat : ContinuousAt x s₀ := hxc.continuousAt (hUo.mem_nhds hs₀)
  have hnO := (hqat.prodMk hxat).eventually
    ((p1he_cc_near_O (C := C) (v := 1) (by decide) hcB' hκL hOBo hOB₀).and
      (p1he_cc_near_O (C := C) (v := 2) (by decide) hcCs hκL hOCo hOC₀))
  have hcE : ∀ κ ∈ La, ContMDiffAt 𝓘(ℝ, (ℂ × p1ccPar) × Q) p1I3 ∞
      (fun κ => p1ttCf L1 L2 Ep (p1ccSw κ.1)) κ := fun κ hκ =>
    p1he_smooth_fst (cf := fun κ => p1ttCf L1 L2 Ep (p1ccSw κ))
      (ContMDiffAt.comp κ.1 (hcf' _ hκ.1.2) (hsw κ.1))
  have e1 := hqat.eventually (p1ng1_ht_near hcB' hκL (H' := τ₂) (H := Hh)
    fun y hy => by rw [hidB]; exact hy.trans_lt hHh3)
  have e2 := hqat.eventually (p1ng1_ht_near hcCs hκL (H' := τ₂) (H := Hh)
    fun y hy => by rw [hidC]; exact hy.trans_lt hHh3)
  have e3 := hqat.eventually (p1ng1_ht_near hcE hκL (H' := τ₂) (H := Hh)
    fun y hy => by
      rw [show p1nf4Mu (fun κ : (ℂ × p1ccPar) × Q => p1ttCf L1 L2 Ep (p1ccSw κ.1))
          (κf s₀) y = y from
        H.base_B' hN₀ h0 y]
      exact hy.trans_lt hHh3)
  obtain ⟨V₄, hV₄s, hV₄o, hs₄⟩ := mem_nhds_iff.1 (((e1.and e2).and e3).and hnO)
  set V := (V₁ ∩ V₂) ∩ (V₃ ∩ V₄) with hV
  have hVo : IsOpen V := (hV₁o.inter hV₂o).inter (hV₃o.inter hV₄o)
  have hVd : IsScDomain S V := p1nsi_isScDomain hVo
  -- the sections
  let ch : S2 → ℝ := fun y => p1nsChit y * χ y + (1 - p1nsChit y) * χ (gwIso_R y)
  have hchc : Continuous ch := by
    have a := (contMDiff_p1nsCut (-1 / 2) 0).continuous
    have b := χ.contMDiff.continuous
    exact (a.mul b).add ((continuous_const.sub a).mul (b.comp gwIso_R.continuous))
  have hch0 : ∀ y, ch y ≠ 0 → p1nsHt y ≤ τ₂ ∧ -τ₂ ≤ p1nsHt y := by
    intro y hy
    have hτ₂0 : (1 : ℝ) / 2 ≤ τ₂ := by linarith
    by_contra hcon
    apply hy
    change p1nsChit y * χ y + (1 - p1nsChit y) * χ (gwIso_R y) = 0
    rcases not_and_or.1 hcon with h | h
    · rw [p1nsChit_one (by linarith [not_le.1 h]), not_not.1 fun h' => h (hχH y h')]; ring
    · have h' := not_le.1 h
      rw [p1nsChit_zero (by linarith), not_not.1 fun h'' : χ (gwIso_R y) ≠ 0 =>
        absurd (hχH _ h'') (not_le.2 (by rw [p1nsHt_R]; linarith))]
      ring
  have hch1 : ∀ y, p1nsHt y ≤ τ₁ → -τ₁ ≤ p1nsHt y → ch y = 1 := by
    intro y h h'
    change p1nsChit y * χ y + (1 - p1nsChit y) * χ (gwIso_R y) = 1
    rw [hχ1 y h, hχ1 (gwIso_R y) (by rw [p1nsHt_R]; linarith)]; ring
  let Z : S 0 → Section E2 chain3.X := fun s =>
    p1ciMk (fun y => p1ccEt1 C (T₁ s) (Sum.inl y))
      (fun y => ch y • EB (κf s) y (ntocEta C (x s) (NTSph.comp chain3.k 1 (p1Mob (cB (κf s)) y))))
      (fun y => χ y • EC (κf s) y (ntocEta C (x s) (NTSph.comp chain3.k 2 (p1Mob (cC (κf s)) y))))
  let W : S 0 → (blocks C.ntAtlas C.δ C.h0 C.hmono) 0 := fun s =>
    ((p1ciTr1 C).comp (p1ccIn1 C)) 0 (T₁ s) + WB s + WC s
  have hWs : IsScSmooth V W := by
    refine ((IsScSmooth.comp hVd (isScDomain_univ _)
      (((p1ciTr1 C).comp (p1ccIn1 C)).isScSmooth (isScDomain_univ _))
      (hT₁s.of_subset hVd fun s hs => hs.1.1) (mapsTo_univ _ _)).add hVd
        (hWBs.of_subset hVd fun s hs => hs.1.2)).add hVd (hWCs.of_subset hVd fun s hs => hs.2.1)
  have hZr : ∀ s ∈ V, IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
      (Z s) (W s) := by
    intro s hs
    obtain ⟨⟨⟨f1, f2⟩, f3⟩, f4⟩ := hV₄s hs.2.2
    have r1 := p1ciTr1_isRep (p1NEta_spec _ _ _ _ (p1ccD1 C) (T₁ s)).2.2.1
    obtain ⟨-, ρ, hρ, hρr⟩ := hWB s hs.1.2
    obtain ⟨-, ρ', hρ', hρr'⟩ := hWC s hs.2.1
    obtain ⟨ξ, hξ, hξe⟩ := hXB _ _ (ntocEta_spec C (x s)).2.2.1
    obtain ⟨ξ', hξ', hξe'⟩ := hXC _ _ (ntocEta_spec C (x s)).2.2.1
    have r2 := hYB _ _ (hρr ξ hξ)
    have r3 := hYC _ _ (hρr' ξ' hξ')
    rw [← hρ] at r2
    rw [← hρ'] at r3
    refine p1ns_isRep_congr ?_ ((r1.add r2).add r3)
    have hsec := (hT₁ s hs.1.1).2.2
    funext w
    obtain ⟨v, y, rfl⟩ := NTSph.exists_comp w
    rcases p1cec_fin3 v with rfl | rfl | rfl
    · change p1ccEt1 C (T₁ s) (Sum.inl y) + 0 + 0 = _
      rw [add_zero, add_zero]; rfl
    · change p1nsChit y • p1ccEt1 C (T₁ s) (Sum.inr y) +
          ch y • EB (κf s) y (ξ (p1nf4Mu cB (κf s) y)) + 0 =
        ch y • EB (κf s) y (ntocEta C (x s) (NTSph.comp chain3.k 1 (p1Mob (cB (κf s)) y)))
      have e : p1ccEt1 C (T₁ s) (Sum.inr y) = 0 := by
        refine (congrFun hsec _).trans ?_
        change χ y • (0 : E2) = 0
        exact smul_zero _
      rw [e, smul_zero, zero_add, add_zero]
      by_cases hy : ch y = 0
      · rw [hy, zero_smul, zero_smul]
      · obtain ⟨g1, g2⟩ := hch0 y hy
        have k1 := f1 y g1
        have k2 := f3 (gwIso_R y) (by rw [p1nsHt_R]; linarith)
        have k3 : p1nf4Mu (fun κ : (ℂ × p1ccPar) × Q => p1ttCf L1 L2 Ep (p1ccSw κ.1))
            (κf s) (gwIso_R y) =
            gwIso_R (p1nf4Mu cB (κf s) y) := H.compat (hqN s (hV₁U hs.1.1)) y
        rw [k3, p1nsHt_R] at k2
        rw [hξe _ k1.le (by linarith)]
        rfl
    · change 0 + 0 + χ y • EC (κf s) y (ξ' (p1nf4Mu cC (κf s) y)) =
        χ y • EC (κf s) y (ntocEta C (x s) (NTSph.comp chain3.k 2 (p1Mob (cC (κf s)) y)))
      rw [add_zero, zero_add]
      by_cases hy : χ y = 0
      · rw [hy, zero_smul, zero_smul]
      · rw [hξe' _ (f2 y (hχH y hy)).le]
        rfl
  have hχ2 : χ (pt 2) = 0 := hχn.self_of_nhds
  have hsA : ∀ s ∈ V, p1ccEt1 C (T₁ s) (Sum.inl (pt 2)) = 0 := fun s hs => by
    refine (congrFun (hT₁ s hs.1.1).2.2 _).trans ?_
    change χ (pt 2) • _ = (0 : E2)
    rw [hχ2, zero_smul]
  have hZc : ∀ s ∈ V, IsContSection ntCentre3.fold (Z s) := by
    intro s hs
    have hc1 := (p1NEta_spec _ _ _ _ (p1ccD1 C) (T₁ s)).1
    have hcx := (ntocEta_spec C (x s)).1
    refine p1ci_isContSection (fun z => ?_) ?_ ?_
    · exact (Topology.IsOpenEmbedding.inl.continuousAt_iff).2 (hc1 (Sum.inl z))
    · exact hchc.smul (hEB.continuous.comp (continuous_const.prodMk (continuous_id.prodMk
        ((p1cs_continuous_ghost hcx (v := 1) (by decide)).comp (p1mx_continuous_mob _)))))
    · exact χ.contMDiff.continuous.smul (hEC.continuous.comp (continuous_const.prodMk
        (continuous_id.prodMk ((p1cs_continuous_ghost hcx (v := 2) (by decide)).comp
          (p1mx_continuous_mob _)))))
  have hAval : ∀ s ∈ V, ∀ y, p1nsHt y ≤ τ₁ →
      p1NPre p1NLoc (p1ccEt1 C (T₁ s)) (Sum.inl y) =
        GA (l s) y (p1ccUx (x s) (NTSph.comp chain3.k 0 (p1Mob (cA (κf s)) y))) := by
    intro s hs y hy
    obtain ⟨-, h2, h3⟩ := hT₁ s hs.1.1
    have a := h3
    refine Eq.trans ?_ (congrArg (GA (l s) y) (p1ccUx_OA_inl hσ (x s) _))
    have e : p1ccEt1 C (T₁ s) (Sum.inl y) = p1NLocInv y (p1heT (p1csA1_isStdNeck C) C.δ C.h0
        C.hmono (p1ccD1 C) cA (fun κ => GA κ.2) (κf s) (p1ccOA hσ 0 (x s)) y) := by
      refine (congrFun h3 _).trans ?_
      change χ y • _ = _
      rw [hχ1 y hy, one_smul]
    exact (congrArg (fun v : E2 => p1NLoc.ex ⟨y, v⟩) e).trans
      (p1NLoc_ex_inv (h2 y (hy.trans h12.le)).2.2)
  have hfixz : ∀ {y : S2} {v : E2}, p1NLoc.ex ⟨y, v⟩ = y → v = 0 := fun {y v} h =>
    p1ng1_ex_inj y (h.trans (p1NLocEx_zero y).symm)
  have hmem : ∀ s ∈ V, W s ∈ ntEu C := by
    intro s hs
    refine p1cc_mem_ntEu hσ (hZc s hs) (p1cc_matching ?_ ?_) (hZr s hs) ?_ ?_
    · change p1ccEt1 C (T₁ s) (Sum.inl (pt 2)) = ch (pt 2) • _
      rw [hsA s hs, not_not.1 fun h => absurd (hch0 (pt 2) h).1 (by
        rw [p1nsHt_pt2]; exact not_le.2 hτ₂), zero_smul]
    · change ch (-pt 2) • _ = χ (pt 2) • _
      rw [hχ2, zero_smul, not_not.1 fun h => absurd (hch0 (-pt 2) h).2 (by
        rw [p1nsHt_neg_two]; exact not_le.2 (by linarith)), zero_smul]
    · exact hfixz ((hAval s hs (pt 0) (by rw [p1nsHt_pt0]; linarith)).trans
        (hz0 s (hV₁U hs.1.1)))
    · exact hfixz ((hAval s hs (pt 1) (by rw [p1nsHt_pt1]; linarith)).trans
        (hz1 s (hV₁U hs.1.1)))
  have hBval : ∀ s ∈ V, ∀ y, (φp).symm (EB (κf s) y
      (ntocEta C (x s) (NTSph.comp chain3.k 1 (p1Mob (cB (κf s)) y)))) =
        GB (l s) y (p1ccUx (x s) (NTSph.comp chain3.k 1 (p1Mob (cB (κf s)) y))) := by
    intro s hs y
    obtain ⟨-, h2, h3⟩ := hOB _ ((hV₄s hs.2.2).2.1 y)
    rw [p1ccUx_gh _ (by decide)]
    exact (congrArg (φp).symm h3).trans ((φp).left_inv h2)
  have hCval : ∀ s ∈ V, ∀ y, (φp).symm (EC (κf s) y
      (ntocEta C (x s) (NTSph.comp chain3.k 2 (p1Mob (cC (κf s)) y)))) =
        GC (l s) y (p1ccUx (x s) (NTSph.comp chain3.k 2 (p1Mob (cC (κf s)) y))) := by
    intro s hs y
    obtain ⟨-, h2, h3⟩ := hOC _ ((hV₄s hs.2.2).2.2 y)
    rw [p1ccUx_gh _ (by decide)]
    exact (congrArg (φp).symm h3).trans ((φp).left_inv h2)
  refine ⟨V, hVo, ⟨⟨hs₁, hs₂⟩, hs₃, hs₄⟩, fun s hs => hV₁U hs.1.1,
    scCod (nt_isScSubspace_Eu C) W, isScSmooth_scCod _ hVo hWs hmem, fun s hs =>
    ⟨(hWB s hs.1.2).1.2, ?_⟩⟩
  have hval : ntocEta C (scCod (nt_isScSubspace_Eu C) W s) = Z s := by
    refine p1cc_eta_eq (hZc s hs) ?_
    have e := scCod_val (nt_isScSubspace_Eu C) (f := W) (hmem s hs)
    exact e.symm ▸ hZr s hs
  refine ⟨fun y hy => ?_, fun y hy hy' => ?_, fun y hy => ?_⟩
  · rw [p1ccUx_A, hval]
    exact hAval s hs y (hy.trans (le_max_left _ _))
  · rw [p1ccUx_gh _ (by decide), hval]
    change (φp).symm (ch y • EB (κf s) y _) = _
    rw [hch1 y (hy.trans (le_max_left _ _)) (by linarith [le_max_left τ (19 / 20 : ℝ)]), one_smul]
    exact hBval s hs y
  · rw [p1ccUx_gh _ (by decide), hval]
    change (φp).symm (χ y • EC (κf s) y _) = _
    rw [hχ1 y (hy.trans (le_max_left _ _)), one_smul]
    exact hCval s hs y

end Far

end GWMemoir
