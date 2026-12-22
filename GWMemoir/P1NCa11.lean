import GWMemoir.P1NCa10

/-!
# The lifts to a chart with one node and to a corner chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 and Lemmas 3.14–3.17, for
the transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a nodal map with one node.

The source is a family `GWMemoir.P1ncSrc`, that is, the points of a chart with one node or the
points near `a₁ ≠ 0`, `a₂ = 0` of a corner chart; the parameters are `GWMemoir.P1ncPar`.

* **`p1nc1_toN`**: the lift to a chart with one node, `c′ = 1`;
* `p1nc1_V_S'`, `p1nc1_ins_V`: the glued map near the node of `B`, and after an insertion there;
* **`p1nc1_toC`**: the lift to a corner chart, `c′ = c(a₁′)`.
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

section Lift

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {g : S2 → S2} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g)
  {O : Set E2} {Ge : E2 → E2} (hOo : IsOpen O) (hGes : ContDiff ℝ ∞ Ge)
  (hOs : ∀ v ∈ O, g ((φp).symm v) ∈ (φp).source)
  (hO : ∀ v ∈ O, Ge v = φp (g ((φp).symm v)))
  {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {V : S 0 → S2 → S2} {θ : S 0 → S2 → E2}
  {a c : S 0 → ℂ} {P : S 0 → ℂ × W} {bf K1 K2 Dp Dm : ℂ × W → ℂ} {M : ℝ} {Vw : Set W}
  {Λ : Set (ℂ × W)} {cA : ℂ × W → p1Conf3}

/-! ## 1. Towards a chart with one node -/

section ToN

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGC : GlueCharts B)
  (hsB : ∀ j, B.s0 j = 1)
  (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw)

local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "ηB" => p1NEta hB δ h0 hmono hDB

include hG hs1 in
/-- The values of `θ` stay in an open set. -/
lemma p1nc1_near_O {O : Set E2} (hOo : IsOpen O) {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0}
    (HS : P1ncSrc hA δ h0 hmono hD U s₀ V θ a c x) (hθO : ∀ y, θ s₀ y ∈ O) :
    ∃ U' : Set (S 0), IsOpen U' ∧ s₀ ∈ U' ∧ U' ⊆ U ∧ ∀ s ∈ U', ∀ y, θ s y ∈ O := by
  have hUo := HS.far.isOpen
  have hs₀ := HS.far.mem
  have hxat : ContinuousAt x s₀ :=
    (HS.x_smooth.isSc1.isSc0.continuousOn_base : ContinuousOn x U).continuousAt
      (hUo.mem_nhds hs₀)
  obtain ⟨_, -, h⟩ := p1ng1_exists_nbhd hA δ h0 hmono hD (fun j => (hs1 j).ge) hOo (x s₀)
    (fun y => by rw [p1ng1_loc_inr, HS.ghost s₀ hs₀]; exact hθO y)
  obtain ⟨U', hU', hU'o, hs'⟩ := mem_nhds_iff.1 (hxat.eventually h)
  refine ⟨U ∩ U', hUo.inter hU'o, ⟨hs₀, hs'⟩, inter_subset_left, fun s hs y => ?_⟩
  have h := (hU' hs.2).1 y
  rwa [p1ng1_loc_inr, HS.ghost s hs.1] at h

set_option maxHeartbeats 1000000 in
-- the far part and the neck step are combined
include hG hs1 hGC hsB hδ0 hδ hW hg hOo hGes hOs hO in
/-- **The lift to a chart with one node.** -/
theorem p1nc1_toN {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0}
    (HS : P1ncSrc hA δ h0 hmono hD U s₀ V θ a c x)
    (HP : P1ncPar U s₀ a c (fun _ => 1) P bf K1 K2 Dp Dm M Vw Λ cA)
    (hθO : ∀ y, θ s₀ y ∈ O)
    (hz1 : ∀ s ∈ U, g (V s (p1Mob (cA (P s)) (pt 1))) = pt 1)
    {N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηB x) ζ)
    {x₀' : (p1NEuSc hB δ h0 hmono hDB) 0} (hx₀' : x₀' ∈ N₂)
    (hx₀V : ∀ y, p1NPre p1NLoc (ηB x₀') (Sum.inl y) = g (V s₀ (p1Mob (cA (P s₀)) y)))
    (hx₀u : ∀ y, p1NPre p1NLoc (ηB x₀') (Sum.inr y) =
      g ((φp).symm (θ s₀ (p1Mob (p1ttCg K1 K2 Dm (P s₀)) y)))) :
    ∃ V₁ : Set (S 0), IsOpen V₁ ∧ s₀ ∈ V₁ ∧ V₁ ⊆ U ∧
      ∃ X : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0, IsScSmooth V₁ X ∧ X s₀ = x₀' ∧
        P1tc1NeckForm bf K1 K2 Dp Dm M Vw P V₁ ∧
        ∀ s ∈ V₁, X s ∈ N₂ ∧
          sdnl_cZ (a s) = Complex.exp (2 * Real.pi * (Dm (P s) - Dp (P s))) * sdnl_cZ (P s).1 ∧
          P1ncRel stdCutoff g (p1Mob (cA (P s))) (p1Mob (p1ttCf K1 K2 Dp (P s)))
            (p1Mob (p1ttCg K1 K2 Dm (P s))) (a s) (P s).1 (c s) 1 (V s)
            (fun y => (φp).symm (θ s y)) (fun y => p1NPre p1NLoc (ηB (X s)) (Sum.inl y))
            (fun y => p1NPre p1NLoc (ηB (X s)) (Sum.inr y)) := by
  obtain ⟨hΛ', -, hcg⟩ := p1tt_families HP.coef.k1_smooth HP.coef.k2_smooth HP.coef.dp_smooth
    HP.coef.dm_smooth
  have hs₀ := HP.mem
  obtain ⟨σ, τ, hσ1, hτ1, hστ, -, hcore⟩ := p1nc1_core hA hD hs1 hB hDB hGC
    hsB hδ0 hδ hW hg hOo hGes
    hOs hO HS HP hθO hN₂o hadm₂ hx₀' (fun y _ => by rw [p1nc1Sc_one]; exact hx₀V y) hx₀u
  obtain ⟨U', hU'o, hsU', hU'U, hU'O⟩ := p1nc1_near_O hA hG hs1 hD hOo HS hθO
  obtain ⟨V₁, hV₁o, hs₁, hV₁U, F, hFs, hF⟩ := p1nc1_far (cg := p1ttCg K1 K2 Dm) hG hs1 hB hsB hDB
    HP.Λ_open hΛ' HP.cA_smooth hcg hg hGes HS.far HP.P_smooth (HP.P_mem s₀ hs₀) (HP.P_la s₀ hs₀)
    HP.cA_iff (fun y hy => p1tc1_cg_zero_pt2 HP.P_zero hy)
    (fun y => by rw [← hx₀V]; exact p1NLocEx_mem_img _ _) hz1 (τ := max τ (19 / 20))
    (max_lt hτ1 (by norm_num)) (le_max_right _ _)
  have hUo₁ : IsOpen (V₁ ∩ U') := hV₁o.inter hU'o
  have hlt : max τ (19 / 20) < (1 + max τ (19 / 20)) / 2 := by
    have : max τ (19 / 20) < 1 := max_lt hτ1 (by norm_num)
    linarith
  have hFu : ∀ s ∈ V₁ ∩ U', ∀ y, p1nsHt y ≤ τ → p1NPre p1NLoc (ηB (F s)) (Sum.inr y) =
      g ((φp).symm (θ s (p1Mob (p1ttCg K1 K2 Dm (P s)) y))) := fun s hs y hy => by
    have hv := hU'O s hs.2 (p1Mob (p1ttCg K1 K2 Dm (P s)) y)
    change p1NLoc.ex ⟨pt 2, ηB (F s) (Sum.inr y)⟩ = _
    rw [(hF s hs.1).2.2 y, p1ccHi_one hlt (hy.trans (le_max_left _ _)), one_smul, p1cc_ex_pt2,
      hO _ hv, (φp).left_inv (hOs _ hv)]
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

/-! ## 2. Towards a corner chart -/

section ToC

variable {C : NTChart chain3 ntCentre3} (h1 : ∀ j, C.A.s0 j = 1)
  (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)

/-- **Near the second node of `B`** the glued map is `u_B`, at the points `S_{c(a)} y` with
`ht(y) ≥ 0`. -/
theorem p1nc1_V_S' {a : ℂ} (ha : a ∈ t4kΛ) (ξ : (ntEuSc C) 0) {y : S2} (hy : 0 ≤ p1nsHt y) :
    p1nc1V a ξ (p1nc1Sc (nodeSa_c a) y) = p1ccUx ξ (NTSph.comp chain3.k 1 (gwIso_R y)) := by
  have e : p1nc1Sc (nodeSa_c a) y = p1ng1Inv (nodeSa_c a) (gwIso_R y) := by
    rw [p1cc_inv_eq, gwIso_R_R, p1nc1Sc_a]
  rw [e]
  refine p1cc_gl_ghost isCutoff_stdCutoff _ (b := 0) ?_ ?_ (p1cc_Ux_ne ξ (by decide) _)
  · linarith [Neck.four_lt_glLength ha.1 ha.2]
  · rw [p1nsHt_R]
    have := p1cc_ht_pt le_rfl 0
    linarith

section Ins

variable {T : (ntEuSc C) 0} {X : (p1ccE2 C) 0} {σ : ℝ} (hs : 1 ≤ σ)
  (L : P1mxLow (p1ccEt2 C (p1ccPB h1 T)) (p1ccEt2 C X) σ)

include hs L in
/-- The insertion at the second node does not change the map on `B` away from the node. -/
lemma p1nc1_ins_B {y : S2} (hy : p1nsHt y < p1nsHt (p1ng1Pt σ 0)) :
    p1ccUx (p1ccIns hσ h1 T (p1ccOA hσ 0 T) X) (NTSph.comp chain3.k 1 (gwIso_R y)) =
      p1ccUx T (NTSph.comp chain3.k 1 (gwIso_R y)) := by
  have hs0 : 0 ≤ σ := by linarith
  have L₁ : P1mxLow (p1ccEt1 C (p1ccOA hσ 0 T)) (p1ccEt1 C (p1ccOA hσ 0 T)) σ :=
    fun _ _ => ⟨rfl, rfl⟩
  by_cases h : 399 / 400 ≤ p1nsHt y
  · rw [p1ccIns_Bl hs0 L₁ L h, ← p1ccUx_PB_inl h1 T h]
    exact congrArg (fun v : E2 => p1NLoc.ex ⟨y, v⟩) (L y hy).1
  · have h400 := p1cc_ht_pt hs0 0
    by_cases h' : 399 / 400 ≤ p1nsHt (gwIso_R y)
    · rw [p1ccIns_Bu hs0 L₁ L (by linarith), p1ccUx_OA_inr hσ _ (by linarith)]
    · exact p1ccIns_Bm hs0 L₁ L (by linarith [not_le.1 h']) (by rw [gwIso_R_R]; exact hy)

include hs L in
/-- **The glued map after an insertion at the second node.** -/
theorem p1nc1_ins_V (a : ℂ) {y : S2} (hy : p1nsHt y < p1nsHt (p1ng1Pt σ 0)) :
    p1nc1V a (p1ccIns hσ h1 T (p1ccOA hσ 0 T) X) (p1nc1Sc (nodeSa_c a) y) =
      p1nc1V a T (p1nc1Sc (nodeSa_c a) y) := by
  have hs0 : 0 ≤ σ := by linarith
  refine p1cc_gl_congr _ a ?_ ?_
  · change p1ccUx _ (NTSph.comp chain3.k 0 _) = p1ccUx _ (NTSph.comp chain3.k 0 _)
    rw [p1ccIns_A hs0 (fun _ _ => ⟨rfl, rfl⟩), p1ccUx_OA_inl]
  · have e : p1cgTheta a (p1nc1Sc (nodeSa_c a) y) = gwIso_R y := by
      rw [p1nc1Sc_a, p1cgTheta_Sc]
    rw [e]
    exact p1nc1_ins_B h1 hσ hs L hy

end Ins

/-- **Two points with the same glued map and the same map on the third sphere** below a height have
the same sections there, near the second node. -/
lemma p1nc1_low {a : ℂ} (ha : a ∈ t4kΛ) {T ξ : (ntEuSc C) 0} {σ : ℝ}
    (hV : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt σ 0) →
      p1nc1V a T (p1nc1Sc (nodeSa_c a) y) = p1nc1V a ξ (p1nc1Sc (nodeSa_c a) y))
    (hU : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt σ 0) → p1nc1U T y = p1nc1U ξ y) :
    P1mxLow (p1ccEt2 C (p1ccPB h1 ξ)) (p1ccEt2 C (p1ccPB h1 T)) σ := by
  intro y hy
  rw [p1ccPB_eta, p1ccPB_eta]
  constructor
  · refine congrArg (fun v : E2 => v + p1ccCe (Sum.inl y)) ?_
    rw [p1ccZB_inl, p1ccZB_inl]
    by_cases h : p1nsHt y ≤ 1 / 2
    · rw [p1ccTh_zero h, zero_smul, zero_smul]
    · have hc0 : 0 ≤ p1nsHt y := by linarith [not_le.1 h]
      have e : p1ccUx T (NTSph.comp chain3.k 1 (gwIso_R y)) =
          p1ccUx ξ (NTSph.comp chain3.k 1 (gwIso_R y)) := by
        rw [← p1nc1_V_S' ha _ hc0, ← p1nc1_V_S' ha _ hc0, hV y hy]
      rw [p1cc_eta_of_Ux e]
  · refine congrArg (fun v : E2 => v + p1ccCe (Sum.inr y)) ?_
    rw [p1ccZB_inr, p1ccZB_inr]
    exact p1cc_eta_of_Ux (hU y hy)

variable (hD : P1NDense hA C.δ C.h0 C.hmono) {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw)

set_option maxHeartbeats 1600000 in
-- the far part and the neck step are combined
include hG hs1 h1 hσ hW hg hOo hGes hOs hO in
/-- **The lift to a corner chart** near a point with `a₁′ ≠ 0`, `a₂′ = 0`: an sc-smooth `ξ(s)` such
that the glued map at `(a₁′(s), a₂′(s))` is `g ∘ (V(s), exp θ(s))` in the sense of `P1ncRel`. -/
theorem p1nc1_toC {x : S 0 → (p1NEuSc hA C.δ C.h0 C.hmono hD) 0} {c' a₁' : S 0 → ℂ}
    (HS : P1ncSrc hA C.δ C.h0 C.hmono hD U s₀ V θ a c x)
    (HP : P1ncPar U s₀ a c c' P bf K1 K2 Dp Dm M Vw Λ cA)
    (ha₁s : IsScSmooth (F := ScBanach.const ℂ) U a₁') (ha₁ : ∀ s ∈ U, a₁' s ∈ t4kΛ)
    (hac : ∀ s ∈ U, c' s = nodeSa_c (a₁' s))
    (hθO : ∀ y, θ s₀ y ∈ O)
    (hz0 : ∀ s ∈ U, g (V s (p1Mob (cA (P s)) (pt 0))) = pt 0)
    (hz1 : ∀ s ∈ U, g (V s (p1Mob (cA (P s)) (pt 1))) = pt 1)
    {N₂ : Set ((p1ccE2 C) 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (C.δ 0) (p1ccEt2 C x) ζ)
    {ξ₀' : (ntEuSc C) 0} (hx₀' : p1ccPB h1 ξ₀' ∈ N₂)
    (hx₀V : ∀ y, p1nc1V (a₁' s₀) ξ₀' y = g (V s₀ (p1Mob (cA (P s₀)) y)))
    (hx₀u : ∀ y, p1nc1U ξ₀' y =
      g ((φp).symm (θ s₀ (p1Mob (p1ttCg K1 K2 Dm (P s₀)) y)))) :
    ∃ V₁ : Set (S 0), IsOpen V₁ ∧ s₀ ∈ V₁ ∧ V₁ ⊆ U ∧
      ∃ ξ : S 0 → (ntEuSc C) 0, IsScSmooth V₁ ξ ∧
        P1tc1NeckForm bf K1 K2 Dp Dm M Vw P V₁ ∧
        ∀ s ∈ V₁,
          sdnl_cZ (a s) = Complex.exp (2 * Real.pi * (Dm (P s) - Dp (P s))) * sdnl_cZ (P s).1 ∧
          P1ncRel stdCutoff g (p1Mob (cA (P s))) (p1Mob (p1ttCf K1 K2 Dp (P s)))
            (p1Mob (p1ttCg K1 K2 Dm (P s))) (a s) (P s).1 (c s) (nodeSa_c (a₁' s)) (V s)
            (fun y => (φp).symm (θ s y)) (p1nc1V (a₁' s) (ξ s)) (p1nc1U (ξ s)) := by
  obtain ⟨hΛ', -, hcg⟩ := p1tt_families HP.coef.k1_smooth HP.coef.k2_smooth HP.coef.dp_smooth
    HP.coef.dm_smooth
  have hs₀ := HP.mem
  have ha₁₀ := ha₁ s₀ hs₀
  obtain ⟨σ, τ, hσ1, hτ1, hστ, hSτ, hcore⟩ := p1nc1_core hA hD hs1 (p1csA2_isStdNeck C) (p1ccD2 C)
    (p1csA2_glueCharts C) (p1cc_s0A2 (C := C) h1) C.hδ0 C.hδ hW hg hOo hGes
    hOs hO HS HP hθO hN₂o hadm₂ hx₀' (fun y hy => by
      rw [← hx₀V, hac s₀ hs₀, p1nc1_V_S ha₁₀ _ hy]; exact p1ccUx_PB_inl h1 _ hy)
      (fun y => (p1ccUx_PB_inr h1 _ y).trans (hx₀u y))
  obtain ⟨V₁, hV₁o, hs₁, hV₁U, T, hTs, hT⟩ := p1nc1_farC (cg := p1ttCg K1 K2 Dm) h1 hσ hA hG hs1 hD
    HP.Λ_open hΛ' HP.cA_smooth hcg hg hOo hGes hOs hO HS.far HS.x_smooth HS.ghost HP.P_smooth
    (HP.P_mem s₀ hs₀) (HP.P_la s₀ hs₀) HP.cA_iff (fun y hy => p1tc1_cg_zero_pt2 HP.P_zero hy)
    (fun y => by rw [← hx₀V]; exact p1nc1_V_img h1 hσ ha₁₀ _ _) hz0 hz1 hθO ha₁s ha₁₀ hτ1
  have hV₁d := p1nsi_isScDomain hV₁o
  -- the readings of `T(s)` near the node of `B`
  have hTV : ∀ s ∈ V₁, ∀ y, 399 / 400 ≤ p1nsHt y →
      p1NPre p1NLoc (p1ccEt2 C (p1ccPB h1 (T s))) (Sum.inl y) =
        p1nc1V (a₁' s) (T s) (p1nc1Sc (c' s) y) := fun s hs y hy => by
    rw [hac s (hV₁U hs), p1nc1_V_S (hT s hs).1 _ hy]; exact p1ccUx_PB_inl h1 _ hy
  have hlow : P1mxLow (p1ccEt2 C (p1ccPB h1 ξ₀')) (p1ccEt2 C (p1ccPB h1 (T s₀))) (σ + 1) := by
    obtain ⟨-, t1, t2⟩ := hT s₀ hs₁
    refine p1nc1_low h1 ha₁₀ (fun y hy => ?_) fun y hy =>
      (t2 y (hy.le.trans hστ)).trans (hx₀u y).symm
    rw [hx₀V, ← hac s₀ hs₀]
    exact t1 _ (hSτ y hy.le)
  obtain ⟨V₂, hV₂o, hs₂, hV₂U, X, hXs, hX0, hXn, hX⟩ := hcore hV₁o hs₁ hV₁U
    (T := fun s => p1ccPB h1 (T s))
    (IsScSmooth.comp hV₁d (isScDomain_univ _) (p1ccPB_smooth h1 (isScDomain_univ _)) hTs
      (mapsTo_univ _ _))
    (VT := fun s => p1nc1V (a₁' s) (T s)) hTV (fun s hs => (hT s hs).2.1)
    (fun s hs y hy => (p1ccUx_PB_inr h1 _ y).trans ((hT s hs).2.2 y hy))
    hlow
  have hV₂d := p1nsi_isScDomain hV₂o
  have hTs' := hTs.of_subset hV₂d hV₂U
  have hOAs : IsScSmooth V₂ fun s => p1ccOA hσ 0 (T s) :=
    IsScSmooth.comp hV₂d (isScDomain_univ _) ((p1ccOA hσ).isScSmooth (isScDomain_univ _)) hTs'
      (mapsTo_univ _ _)
  have hξs := p1ccIns_smooth hσ h1 hV₂d hTs' hOAs hXs
  have hrel : ∀ s ∈ V₂,
      sdnl_cZ (a s) = Complex.exp (2 * Real.pi * (Dm (P s) - Dp (P s))) * sdnl_cZ (P s).1 ∧
      P1ncRel stdCutoff g (p1Mob (cA (P s))) (p1Mob (p1ttCf K1 K2 Dp (P s)))
        (p1Mob (p1ttCg K1 K2 Dm (P s))) (a s) (P s).1 (c s) (nodeSa_c (a₁' s)) (V s)
        (fun y => (φp).symm (θ s y))
        (p1nc1V (a₁' s) (p1ccIns hσ h1 (T s) (p1ccOA hσ 0 (T s)) (X s)))
        (p1nc1U (p1ccIns hσ h1 (T s) (p1ccOA hσ 0 (T s)) (X s))) := by
    intro s hs
    obtain ⟨-, -, x3, x4, x5⟩ := hX s hs
    have hsU := hV₁U (hV₂U hs)
    have L₁ : P1mxLow (p1ccEt1 C (p1ccOA hσ 0 (T s))) (p1ccEt1 C (p1ccOA hσ 0 (T s))) (σ + 1) :=
      fun _ _ => ⟨rfl, rfl⟩
    have hσ0 : 0 ≤ σ + 1 := by linarith
    refine ⟨x3, ?_⟩
    have hcc := hac s hsU
    have r1 : ∀ y, 399 / 400 ≤ p1nsHt y → p1NPre p1NLoc (p1ccEt2 C (X s)) (Sum.inl y) =
        p1nc1V (a₁' s) (p1ccIns hσ h1 (T s) (p1ccOA hσ 0 (T s)) (X s)) (p1nc1Sc (c' s) y) :=
      fun y hy => by rw [hcc, p1nc1_V_S (ha₁ s hsU) _ hy, p1ccIns_Bl hσ0 L₁ x4 hy]
    have r2 : ∀ y, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) →
        p1nc1V (a₁' s) (p1ccIns hσ h1 (T s) (p1ccOA hσ 0 (T s)) (X s)) (p1nc1Sc (c' s) y) =
          p1nc1V (a₁' s) (T s) (p1nc1Sc (c' s) y) := fun y hy => by
      rw [hcc]; exact p1nc1_ins_V h1 hσ (by linarith) x4 _ hy
    have r4 : ∀ y, p1NPre p1NLoc (p1ccEt2 C (X s)) (Sum.inr y) =
        p1nc1U (p1ccIns hσ h1 (T s) (p1ccOA hσ 0 (T s)) (X s)) y := fun y => by
      unfold p1nc1U
      rw [p1ccIns_C hσ0 x4 y]
    have r3 := x5 (p1nc1_V_continuous h1 hσ (ha₁ s hsU) _) (p1nc1_U_continuous hσ _)
      (p1nc1_U_ne _) r1 r4 r2
    rw [hcc] at r3
    exact r3
  exact ⟨V₂, hV₂o, hs₂, fun s hs => hV₁U (hV₂U hs), _, hξs, hXn, hrel⟩

end ToC

end Lift

end GWMemoir
