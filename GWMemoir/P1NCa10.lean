import GWMemoir.P1NCa9
import GWMemoir.P1TCa3

/-!
# The neck step for families of maps near one node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.57, p. 58) and
Lemmas 3.14–3.17, for the transitions between charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near a nodal map with
one node.

The source is `GWMemoir.P1ncSrc`: the map `V(s)` on the first sphere, `exp(θ(s))` on the second one,
the parameter `a(s)` and the scale `c(s)`.  The target has the scale `c′(s)`, and the domain maps
satisfy `D_A ∘ S_{c′} = S_c ∘ D_B`.

* `p1nc1_Sc_ht`, `p1nc1_ht_near_ge`: heights;
* `P1ncPar`: the parameters of a transition along an sc-smooth family;
* **`p1nc1_core`**: from a section `T(s)` with the correct values away from the node to a section
  `X(s)` with the relation `GWMemoir.P1ncRel`.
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

/-! ## 1. Heights -/

/-- **The scalings `S_c` with `|c| ≥ m` keep the points of height `≤ h < 1` away from `e₂`.** -/
lemma p1nc1_Sc_ht {m h : ℝ} (hm : 0 < m) (hh : h < 1) : ∃ τ < 1, ∀ c : ℂ, m ≤ ‖c‖ →
    ∀ y, p1nsHt y ≤ h → p1nsHt (p1nc1Sc c y) ≤ τ := by
  set t : ℝ := (1 - h) / 2 with ht
  have ht0 : 0 < t := by rw [ht]; linarith
  refine ⟨(1 - m ^ 2 * t) / (1 + m ^ 2 * t), ?_, fun c hc y hy => ?_⟩
  · rw [div_lt_one (by positivity)]
    have : 0 < m ^ 2 * t := by positivity
    linarith
  by_cases h2 : y = -pt 2
  · rw [h2, p1nc1Sc_neg, p1nsHt_neg_two, le_div_iff₀ (by positivity)]
    linarith
  · have e : y = nodeU_chart.symm (nodeU_chart y) := (nodeSa_chi_symm_chi h2).symm
    have hc0 : c ≠ 0 := norm_pos_iff.1 (hm.trans_le hc)
    rw [e, p1nsHt_symm] at hy
    rw [e, p1nc1Sc_chi hc0, p1nsHt_symm, norm_mul]
    set r := ‖nodeU_chart y‖
    have hr0 : 0 ≤ r := norm_nonneg _
    have hr : t ≤ r ^ 2 := by
      rw [div_le_iff₀ (by positivity)] at hy
      nlinarith [sq_nonneg r]
    have h3 : m ^ 2 * t ≤ (‖c‖ * r) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul (pow_le_pow_left₀ hm.le hc 2) hr ht0.le (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

variable {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]

/-- **Points near `e₂` stay near `e₂`** under the Möbius maps near one that fixes `e₂`. -/
theorem p1nc1_ht_near_ge {Λ : Set Pa} {cf : Pa → p1Conf3}
    (hcf : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ) {κ₀ : Pa} (hκ₀ : κ₀ ∈ Λ)
    (h2 : p1Mob (cf κ₀) (pt 2) = pt 2) {H : ℝ} (hH : H < 1) :
    ∃ h < 1, ∀ᶠ κ in 𝓝 κ₀, ∀ y : S2, h ≤ p1nsHt y → H < p1nsHt (p1Mob (cf κ) y) := by
  have hht : Continuous p1nsHt := contMDiff_p1nsHt.continuous
  have hc : Continuous fun y => p1nsHt (p1Mob (cf κ₀) y) := hht.comp (p1nf4Mu cf κ₀).continuous
  -- the points of height `≤ H` after the map at `κ₀` have height `< h`
  obtain ⟨h, hh1, hh⟩ : ∃ h < 1, ∀ y, h ≤ p1nsHt y → H < p1nsHt (p1Mob (cf κ₀) y) := by
    have hK : IsCompact {y : S2 | p1nsHt (p1Mob (cf κ₀) y) ≤ H} :=
      (isClosed_le hc continuous_const).isCompact
    rcases ({y : S2 | p1nsHt (p1Mob (cf κ₀) y) ≤ H}).eq_empty_or_nonempty with he | hne
    · refine ⟨0, one_pos, fun y _ => not_le.1 fun h => ?_⟩
      have : y ∉ {y : S2 | p1nsHt (p1Mob (cf κ₀) y) ≤ H} := by rw [he]; exact notMem_empty y
      exact this h
    · obtain ⟨y₀, hy₀, hmax⟩ := hK.exists_isMaxOn hne hht.continuousOn
      have hlt : p1nsHt y₀ < 1 := p1ng1_ht_lt_one fun e => by
        have h' : p1nsHt (p1Mob (cf κ₀) y₀) ≤ H := hy₀
        rw [e, h2, p1nsHt_pt2] at h'
        linarith
      obtain ⟨h, h1, h1'⟩ := exists_between hlt
      exact ⟨h, h1', fun y hy => not_le.1 fun h' => absurd (hmax h') (not_le.2 (h1.trans_le hy))⟩
  refine ⟨h, hh1, ?_⟩
  have hK : IsCompact {y : S2 | h ≤ p1nsHt y} := (isClosed_le continuous_const hht).isCompact
  refine hK.eventually_forall_of_forall_eventually
    (P := fun κ y => H < p1nsHt (p1nf4Mu cf κ y)) fun y hy => ?_
  have hc : ContinuousAt (fun q : Pa × S2 => p1nsHt (p1nf4Mu cf q.1 q.2)) (κ₀, y) :=
    hht.continuousAt.comp (contMDiffAt_p1nf4Mu hcf hκ₀ y).continuousAt
  exact hc.eventually (lt_mem_nhds (hh y hy))

/-! ## 2. The parameters -/

/-- **The parameters of a transition along a family** `s ∈ U`: the parameter `P(s) = (a′, v)` of the
neck coefficients, the Möbius map `D_A` of the first sphere, and the two scales `c`, `c′`. -/
structure P1ncPar {S : ScBanach} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W]
    (U : Set (S 0)) (s₀ : S 0) (a c c' : S 0 → ℂ) (P : S 0 → ℂ × W) (bf K1 K2 Dp Dm : ℂ × W → ℂ)
    (M : ℝ) (Vw : Set W) (Λ : Set (ℂ × W)) (cA : ℂ × W → p1Conf3) : Prop where
  isOpen : IsOpen U
  mem : s₀ ∈ U
  P_smooth : IsScSmooth (F := ScBanach.const (ℂ × W)) U P
  P_zero : (P s₀).1 = 0
  coef : P1tc1Coef (P s₀).2 bf K1 K2 Dp Dm M Vw
  Λ_open : IsOpen Λ
  cA_smooth : ∀ κ ∈ Λ, ContMDiffAt 𝓘(ℝ, ℂ × W) p1I3 ∞ cA κ
  c'_smooth : IsScSmooth (F := ScBanach.const ℂ) U c'
  c'_ne : ∀ s ∈ U, c' s ≠ 0
  P_mem : ∀ s ∈ U, P s ∈ Λ
  P_la : ∀ s ∈ U, P s ∈ p1ttLa K1 K2
  P_bf : ∀ s ∈ U, bf (P s) = a s
  zero : ∀ s ∈ U, a s = 0 ↔ (P s).1 = 0
  scale : ∀ s ∈ U, ∀ y, p1Mob (cA (P s)) (p1nc1Sc (c' s) y) =
    p1nc1Sc (c s) (p1Mob (p1ttCf K1 K2 Dp (P s)) y)

namespace P1ncPar

variable {S : ScBanach} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W]
  {U : Set (S 0)} {s₀ : S 0} {a c c' : S 0 → ℂ} {P : S 0 → ℂ × W} {bf K1 K2 Dp Dm : ℂ × W → ℂ}
  {M : ℝ} {Vw : Set W} {Λ : Set (ℂ × W)} {cA : ℂ × W → p1Conf3}

lemma mono (H : P1ncPar U s₀ a c c' P bf K1 K2 Dp Dm M Vw Λ cA) {U' : Set (S 0)} (hU' : IsOpen U')
    (hs : s₀ ∈ U') (hsub : U' ⊆ U) : P1ncPar U' s₀ a c c' P bf K1 K2 Dp Dm M Vw Λ cA where
  isOpen := hU'
  mem := hs
  P_smooth := H.P_smooth.of_subset (p1nsi_isScDomain hU') hsub
  P_zero := H.P_zero
  coef := H.coef
  Λ_open := H.Λ_open
  cA_smooth := H.cA_smooth
  c'_smooth := H.c'_smooth.of_subset (p1nsi_isScDomain hU') hsub
  c'_ne s h := H.c'_ne s (hsub h)
  P_mem s h := H.P_mem s (hsub h)
  P_la s h := H.P_la s (hsub h)
  P_bf s h := H.P_bf s (hsub h)
  zero s h := H.zero s (hsub h)
  scale s h := H.scale s (hsub h)

variable (H : P1ncPar U s₀ a c c' P bf K1 K2 Dp Dm M Vw Λ cA)

include H in
/-- `D_A` fixes the node at the base point. -/
lemma cA_pt2 : p1Mob (cA (P s₀)) (pt 2) = pt 2 := by
  have h := H.scale s₀ H.mem (pt 2)
  rwa [p1nc1Sc_pt2, p1tt_cf_zero_at H.P_zero, p1nc1Sc_pt2] at h

include H in
lemma cA_iff (y : S2) : p1Mob (cA (P s₀)) y = pt 2 ↔ y = pt 2 :=
  ⟨fun h => p1Mob_injective _ (h.trans H.cA_pt2.symm), fun h => by rw [h, H.cA_pt2]⟩

end P1ncPar

/-! ## 3. The neck step -/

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

local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "ηB" => p1NEta hB δ h0 hmono hDB

set_option maxHeartbeats 1600000 in
-- the neck step is combined with the choice of the heights
include hGC hδ0 hδ hW hs1 hsB in
/-- **The neck step.**  Let `T(s)` have the map `V_T(s) ∘ S_{c′}` near the node, where
`V_T = g ∘ V ∘ D_A` at height `≤ τ`, and the map `g ∘ exp(θ) ∘ D_C` on the second sphere at height
`≤ τ`.  Then there is an sc-smooth `X(s)`, equal to `T(s)` below the height of `y(σ + 1)`, for which
every pair of maps `V′`, `u′` with these values satisfies the relation `P1ncRel`. -/
theorem p1nc1_core {g : S2 → S2} (hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ g)
    {O : Set E2} {Ge : E2 → E2} (hOo : IsOpen O) (hGes : ContDiff ℝ ∞ Ge)
    (hOs : ∀ v ∈ O, g ((φp).symm v) ∈ (φp).source)
    (hO : ∀ v ∈ O, Ge v = φp (g ((φp).symm v)))
    {S : ScBanach} {U : Set (S 0)} {s₀ : S 0} {V : S 0 → S2 → S2} {θ : S 0 → S2 → E2}
    {a c c' : S 0 → ℂ} {x : S 0 → (p1NEuSc hA δ h0 hmono hD) 0}
    (HS : P1ncSrc hA δ h0 hmono hD U s₀ V θ a c x)
    {P : S 0 → ℂ × W} {bf K1 K2 Dp Dm : ℂ × W → ℂ} {M : ℝ} {Vw : Set W} {Λ : Set (ℂ × W)}
    {cA : ℂ × W → p1Conf3} (HP : P1ncPar U s₀ a c c' P bf K1 K2 Dp Dm M Vw Λ cA)
    (hθO : ∀ y, θ s₀ y ∈ O)
    {N₂ : Set ((p1NEuSc hB δ h0 hmono hDB) 0)} (hN₂o : IsOpen N₂)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2, P1NGluNeck 1 (δ 0) (ηB x) ζ)
    {x₀' : (p1NEuSc hB δ h0 hmono hDB) 0} (hx₀' : x₀' ∈ N₂)
    (hx₀V : ∀ y, 399 / 400 ≤ p1nsHt y → p1NPre p1NLoc (ηB x₀') (Sum.inl y) =
      g (V s₀ (p1Mob (cA (P s₀)) (p1nc1Sc (c' s₀) y))))
    (hx₀u : ∀ y, p1NPre p1NLoc (ηB x₀') (Sum.inr y) =
      g ((φp).symm (θ s₀ (p1Mob (p1ttCg K1 K2 Dm (P s₀)) y)))) :
    ∃ σ τ : ℝ, 1 ≤ σ ∧ τ < 1 ∧ p1nsHt (p1ng1Pt (σ + 1) 0) ≤ τ ∧
      (∀ y, p1nsHt y ≤ p1nsHt (p1ng1Pt (σ + 1) 0) → p1nsHt (p1nc1Sc (c' s₀) y) ≤ τ) ∧
      ∀ {U₁ : Set (S 0)}, IsOpen U₁ → s₀ ∈ U₁ → U₁ ⊆ U →
      ∀ {T : S 0 → (p1NEuSc hB δ h0 hmono hDB) 0}, IsScSmooth U₁ T → ∀ {VT : S 0 → S2 → S2},
      (∀ s ∈ U₁, ∀ y, 399 / 400 ≤ p1nsHt y →
        p1NPre p1NLoc (ηB (T s)) (Sum.inl y) = VT s (p1nc1Sc (c' s) y)) →
      (∀ s ∈ U₁, ∀ y, p1nsHt y ≤ τ → VT s y = g (V s (p1Mob (cA (P s)) y))) →
      (∀ s ∈ U₁, ∀ y, p1nsHt y ≤ τ → p1NPre p1NLoc (ηB (T s)) (Sum.inr y) =
        g ((φp).symm (θ s (p1Mob (p1ttCg K1 K2 Dm (P s)) y)))) →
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
            P1ncRel stdCutoff g (p1Mob (cA (P s))) (p1Mob (p1ttCf K1 K2 Dp (P s)))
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
  have hφr : ∀ v : E2, φp ((φp).symm v) = v := p1ng_phi_symm
  obtain ⟨σ, hσ, hneck⟩ := p1tc1_neck hA hD hs1 hB hDB hGC (p1n_sigDisc_of_one hB hsB) hsB hδ0 hδ
    hW isCutoff_stdCutoff hg.continuous hOo hGes hOs hO HP.coef hUo HS.a_smooth HS.x_smooth
    HP.P_smooth HP.P_bf HP.zero hs₀ (Prod.ext HP.P_zero rfl) HS.adm hN₂o hadm₂ hx₀'
    (fun y => by rw [hxi s₀ hs₀, hφr]; exact hθO y) one_pos (max 1 σ₁)
  have hσ1 : 1 ≤ σ := (le_max_left _ _).trans hσ
  have hσh : h₁ ≤ p1nsHt (p1ng1Pt σ 0) := by
    rcases ((le_max_right _ _).trans hσ).eq_or_lt with e | e
    · rw [← e]; exact hσ₁.le
    · exact hσ₁.le.trans ((p1ng1_ht_pt_lt 0 0).2 e).le
  set hσ' : ℝ := p1nsHt (p1ng1Pt (σ + 1) 0) with hhσ'
  have hσ'1 : hσ' < 1 := p1ng1_ht_pt_lt_one _
  -- the height `τ`
  have hc'0 : 0 < ‖c' s₀‖ := norm_pos_iff.2 (HP.c'_ne s₀ hs₀)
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
  have hev5 : ∀ᶠ s in 𝓝 s₀, ‖c' s₀‖ / 2 < ‖c' s‖ :=
    hc'at.norm.eventually (lt_mem_nhds (by linarith))
  obtain ⟨V₀, hV₀, hV₀o, hs₀V₀⟩ := eventually_nhds_iff.1
    ((hPat.eventually (hev1.and (hev2.and hev3))).and (hev4.and hev5))
  set U₂ := U₁ ∩ V₀ with hU₂
  have hU₂o : IsOpen U₂ := hU₁.inter hV₀o
  have hU₂d := p1nsi_isScDomain hU₂o
  have hScτ : ∀ s ∈ V₀, ∀ y, p1nsHt y ≤ hσ' → p1nsHt (p1nc1Sc (c' s) y) ≤ max τ' hσ' :=
    fun s hs y hy => (hτ' _ (hV₀ s hs).2.2.le y hy).trans (le_max_left _ _)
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
      · rw [hTV s hs.1 _ k1, hVT s hs.1 _ (hScτ s hs.2 _ k2), HP.scale s hsU,
          HS.near s hsU _ k3.le]
      · rw [hTu s hs.1 _ (k2.trans (le_max_right _ _)), hxi s hsU])
    hlow
    (fun s' hs' t => by
      have k1 := p1cc_ht_pt (show (0 : ℝ) ≤ s' by linarith) t
      have k3 := (hV₀ s₀ hs₀V₀).1.1 _ (hge t hs')
      have e : ((0 : ℂ), (P s₀).2) = P s₀ := Prod.ext HP.P_zero.symm rfl
      rw [e]
      refine ⟨?_, ?_⟩
      · rw [hx₀V _ k1, HP.scale s₀ hs₀, HS.near s₀ hs₀ _ k3.le]
      · rw [hx₀u, hxi s₀ hs₀])
  refine ⟨V₁, hV₁o, hs₁, fun s hs => (hV₁U hs).2.1, X, hXs, hX0, hXn, fun s hs => ?_⟩
  have hsU := (hV₁U hs).1
  have hs1' := (hV₁U hs).2.1
  have hs0 := (hV₁U hs).2.2
  obtain ⟨x1, -, x3, x4, x5, x6, x7⟩ := hX s hs
  obtain ⟨⟨k1, k2, k3⟩, ⟨k4, k5⟩, -⟩ := hV₀ s hs0
  refine ⟨x1, hScτ s hs0, x4, x5, fun {V' u'} hV'c hu'c hu'ne hXV hXu hV'T => ?_⟩
  have hθc : Continuous fun y => (φp).symm (θ s y) := by
    have := (p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD (x s)).1).comp continuous_inr
    exact this.congr fun y => hxi s hsU y
  refine p1nc1_rel isCutoff_stdCutoff hg.continuous (p1mx_continuous_mob _) (p1mx_continuous_mob _)
    (HS.cont s hsU) hθc hV'c hu'c (fun z => p1ng_symm_ne _) hu'ne hσ1 (HP.scale s hsU)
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

end GWMemoir
