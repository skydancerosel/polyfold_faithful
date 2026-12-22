import GWMemoir.P1NN108
import GWMemoir.P1NSmInv21

/-!
# From an ambient lift to a lift between two ghost-bubble charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.2, Lemmas 3.14–3.17
(pp. 72–76).

* **`p1ng1_mu_kappa`**: for `κ = (a′, v)` with `a′ ≠ 0` in the parameter set, `P = p1nf4P h Z κ`
  and `c = h(c(a′), Z v)`: `μ_P(χ⁻¹κ(c)) = χ⁻¹κ(c(a′))`;
* `p1ng1_USa_of_rel`: the relation `⊕_{a′} exp(η′) = g ∘ ⊕_a exp(η) ∘ M_{p(κ)}`,
  `g = M_{c′}⁻¹M_c`, in the normalized form `u_{q′} ∘ μ_P = u_q`;
* `p1ng1G`, **`p1ng1_isScSmoothOn`**: an sc-smooth map between open subsets of `ℂ ⊕ E_{u₀}`
  which maps `O_r` to `O_{r'}` gives an sc-smooth map between the charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. The marked point `χ⁻¹κ(c)` -/

/-- `κ(κ⁻¹(k)) = k` when `|κ⁻¹(k)| < 1/4`. -/
lemma p1ng1_kappa_kInv {κ : ℂ} (h4 : ‖p1cfKInv κ‖ < 1 / 4) : nodeSa_kappa (p1cfKInv κ) = κ := by
  by_cases hw : (1 : ℂ) - κ ^ 2 = 0
  · exfalso
    have hs : p1cfSq (1 - κ ^ 2) = 1 := by rw [hw, p1cfSq]; simp
    have hk : ‖κ‖ = 1 := by
      have h1 : κ ^ 2 = 1 := (sub_eq_zero.1 hw).symm
      have h2 : ‖κ‖ ^ 2 = 1 := by rw [← norm_pow, h1, norm_one]
      nlinarith [norm_nonneg κ]
    rw [p1cfKInv, hs, norm_div, norm_mul, Complex.norm_I, hk] at h4
    norm_num at h4
  · set s := p1cfSq (1 - κ ^ 2) with hs_def
    have hs : s ^ 2 = 1 - κ ^ 2 := p1cfSq_sq hw
    by_cases hκ0 : κ = 0
    · rw [hκ0, p1cf_kInv_zero, p1nn_kappa_zero]
    have hd : 1 + s ≠ 0 := fun hd => by
      have h1 : s = -1 := by linear_combination hd
      rw [h1] at hs
      have : κ ^ 2 = 0 := by linear_combination hs
      exact hκ0 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have e1 : 1 - p1cfKInv κ ^ 2 = 2 / (1 + s) := by
      rw [p1cfKInv, ← hs_def]
      field_simp
      linear_combination hs - κ ^ 2 * Complex.I_sq
    unfold nodeSa_kappa
    rw [e1, p1cfKInv, ← hs_def]
    field_simp
    linear_combination -Complex.I_sq

section Mu

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {z₀ : ℂ} {h : ℂ × ℂ → ℂ} {ρ : ℝ} {Z : W → ℂ}

/-- **`μ_P(χ⁻¹κ(c)) = χ⁻¹κ(c(a′))`**, `c = h(c(a′), Z v)`, `a′ ≠ 0`. -/
theorem p1ng1_mu_kappa (hIB : p1nexIB z₀ h ρ) {κ : ℂ × W}
    (hκ : κ ∈ p1nf4LamC h Z (Metric.ball ((0 : ℂ), z₀) ρ)) (ha : κ.1 ≠ 0)
    (h4 : ‖sdnl_cZ κ.1‖ < 1 / 4) (hP0 : p1nf4P h Z κ ≠ pt 0) (hP2 : p1nf4P h Z κ ≠ pt 2) :
    p1nnMu (p1nf4P h Z κ) hP0 hP2
        (nodeU_chart.symm (nodeSa_kappa (h (sdnl_cZ κ.1, Z κ.2)))) =
      nodeU_chart.symm (nodeSa_kappa (sdnl_cZ κ.1)) := by
  obtain ⟨hO, hn1, hn2, hzc, hl0, hDen⟩ := hκ
  have hPn := (p1nf4_P_ne (κ := κ) hl0 hDen).2.2
  set c := h (sdnl_cZ κ.1, Z κ.2) with hc
  have heq : c * p1ncLfCt c (Z κ.2) = sdnl_cZ κ.1 := (hIB _ hO).1.1
  have hχ : nodeU_chart (p1nf4P h Z κ) = p1ncLfPi c (Z κ.2) := by
    rw [p1nf4P, nodeSa_chi_chi_symm]
  have hk : p1cfKInv (p1nnMk (p1ncLfPi c (Z κ.2)) c) = sdnl_cZ κ.1 := by
    rw [p1nn_kInv_mk]; exact heq
  have hd : 1 + (p1nnLam (nodeU_chart (p1nf4P h Z κ)) - 1) *
      nodeU_chart (nodeU_chart.symm (nodeSa_kappa c)) ≠ 0 := by
    rw [hχ, nodeSa_chi_chi_symm]
    intro h0
    have : p1nnMk (p1ncLfPi c (Z κ.2)) c = 0 := by rw [p1nnMk, p1nnM, h0, div_zero]
    rw [this, p1cf_kInv_zero] at hk
    exact ha (p1pm_cZ_eq_zero.1 hk.symm)
  rw [p1nn_mu_of_den hPn (nodeSa_chi_symm_ne _) hd, hχ, nodeSa_chi_chi_symm]
  have h4' : ‖p1cfKInv (p1nnMk (p1ncLfPi c (Z κ.2)) c)‖ < 1 / 4 := by rw [hk]; exact h4
  have := p1ng1_kappa_kInv h4'
  rw [hk] at this
  rw [this]; rfl

end Mu

/-! ## 2. The relation of the normalized maps -/

section USa

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {h : ℂ × ℂ → ℂ} {ρ : ℝ} {Z : W → ℂ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- **The relation of the two glued maps in the normalized form.** -/
theorem p1ng1_USa_of_rel {c c' : p1Conf3} {β : ℝ → ℝ} {O : Set (ℂ × ℂ)} {κ : ℂ × W}
    (hκ : κ ∈ p1nf4LamC h Z O) (ha' : κ.1 ≠ 0) {a : ℂ} (ha : a ≠ 0)
    (hc : sdnl_cZ a = h (sdnl_cZ κ.1, Z κ.2)) {x x' : EU 0}
    (hrel : ∀ y, p1NGl β κ.1 (p1NPre p1NLoc (ηe x')) y =
      p1MobInv c' (p1Mob c (p1NGl β a (p1NPre p1NLoc (ηe x)) (p1Mob (p1nf4Cf h Z κ) y))))
    (hP0 : p1nf4P h Z κ ≠ pt 0) (hP2 : p1nf4P h Z κ ≠ pt 2) (y : S2) :
    p1nnUSa c' β κ.1 x' (p1nnMu (p1nf4P h Z κ) hP0 hP2 y) = p1nnUSa c β a x y := by
  obtain ⟨hO, hn1, hn2, hzc, hl0, hDen⟩ := hκ
  have e1 : sdnl_cZ κ.1 = nodeSa_c κ.1 := sdnl_cZ_eq ha'
  have e2 : h (sdnl_cZ κ.1, Z κ.2) = nodeSa_c a := by rw [← hc, sdnl_cZ_eq ha]
  have hcf : p1nf4Cf h Z κ = p1nf4Dom (sdnl_cZ κ.1) (h (sdnl_cZ κ.1, Z κ.2)) (p1nf4P h Z κ) := rfl
  have hne : ∀ {w : ℂ}, ‖w‖ < 1 → w ≠ 1 ∧ w ≠ Complex.I := fun {w} hw =>
    ⟨fun e => by rw [e, norm_one] at hw; exact lt_irrefl _ hw,
      fun e => by rw [e, Complex.norm_I] at hw; exact lt_irrefl _ hw⟩
  set w := nodeSa_mobInv (nodeSa_c κ.1) (p1nnMu (p1nf4P h Z κ) hP0 hP2 y) with hw
  have hw1 : nodeSa_mob (nodeSa_c κ.1) w = p1nnMu (p1nf4P h Z κ) hP0 hP2 y := by
    rw [hw]
    exact nodeSa_mob_mobInv (hne (e1 ▸ hn1)).1 (hne (e1 ▸ hn1)).2 _
  have hw2 : p1Mob (p1nf4Cf h Z κ) w = nodeSa_mobInv (nodeSa_c a) y := by
    rw [hcf, p1nf4_mob_dom hn1 hn2 hP0 hP2, e2, e1, hw1]
    congr 1
    exact p1MobInv_p1Mob _ y
  change p1Mob c' (p1NGl β κ.1 (p1NPre p1NLoc (ηe x')) w) =
    p1Mob c (p1NGl β a (p1NPre p1NLoc (ηe x)) (nodeSa_mobInv (nodeSa_c a) y))
  rw [hrel, hw2, p1Mob_p1MobInv]

end USa

/-! ## 3. Maps between the charts -/

section Chart

variable {c c' : p1Conf3} {r r' : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h' : P1NFRad hA δ h0 hmono hD c' r') (hS' : P1NPSig hA δ h0 hmono hD r')
  (h1 : ∀ j, A.s0 j = 1)
  (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
  (hN' : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h' ⊆ ⋃ i, Ob i)

local notation "Φ₁" => p1nstN s h hS h1 hN (haut := haut)
local notation "Φ₂" => p1nstN s h' hS' h1 hN' (haut := haut)
set_option quotPrecheck false in
local notation "EN" => (ScBanach.const ℂ).prod (p1NEuSc hA δ h0 hmono hD)

open Classical in
/-- **The chart map of an ambient map** `F`: `q ↦ F(q)` where `F(q) ∈ O_{r'}`. -/
def p1ng1G (q₀' : (Φ₂).O) (F : EN 0 → EN 0) (q : (Φ₁).O) : (Φ₂).O :=
  if hq : F q.down.1 ∈ p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r' then ULift.up ⟨_, hq⟩ else q₀'

lemma p1ng1G_val {q₀' : (Φ₂).O} {F : EN 0 → EN 0} {q : (Φ₁).O}
    (hq : F q.down.1 ∈ p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r') :
    (p1ng1G s h hS h' hS' h1 hN hN' q₀' F q).down.1 = F q.down.1 := by
  have e : p1ng1G s h hS h' hS' h1 hN hN' q₀' F q =
      (ULift.up ⟨_, hq⟩ : ULift.{1} (p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r')) := dif_pos hq
  rw [e]

/-- **The chart map of an sc-smooth ambient map is sc-smooth.** -/
theorem p1ng1_isScSmoothOn (q₀' : (Φ₂).O) {V : Set (EN 0)} (hVo : IsOpen V) {F : EN 0 → EN 0}
    (hF : IsScSmooth (E := EN) (F := EN) V F)
    (hFO : ∀ x ∈ V, x ∈ p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r →
      F x ∈ p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r') :
    (Φ₁).P.IsScSmoothOn (Φ₂).P (p1ng1G s h hS h' hS' h1 hN hN' q₀' F)
      {q : (Φ₁).O | q.down.1 ∈ V} := by
  have hc : Continuous fun q : (Φ₁).O => q.down.1 :=
    continuous_subtype_val.comp continuous_uliftDown
  have hUo : IsOpen {q : (Φ₁).O | q.down.1 ∈ V} := hVo.preimage hc
  have hcont : ContinuousOn (p1ng1G s h hS h' hS' h1 hN hN' q₀' F)
      {q : (Φ₁).O | q.down.1 ∈ V} := by
    have hind : Topology.IsInducing
        (fun z : ULift.{1} (p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r') => z.down.1) :=
      Topology.IsInducing.subtypeVal.comp Homeomorph.ulift.isInducing
    refine hind.continuousOn_iff.2 ?_
    exact ((hF 0).continuousOn_base.comp hc.continuousOn fun q hq => hq).congr fun q hq =>
      p1ng1G_val s h hS h' hS' h1 hN hN' (hFO _ hq q.down.2)
  refine MPolyfold.IsScSmoothOn.of_exists_charts hUo hcont fun q hq => ?_
  set φ := saURetractChart (p1n_isScRetract hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ h.pos)
  set ψ := saURetractChart (p1n_isScRetract hA δ h0 hmono hD hG hσ hδ0 hβ r')
    (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ h'.pos)
  have hφ : (Φ₁).P.IsChart φ := (Φ₁).P.isChart_of_mem (mem_singleton _)
  have hψ : (Φ₂).P.IsChart ψ := (Φ₂).P.isChart_of_mem (mem_singleton _)
  refine ⟨φ, ψ, {q : (Φ₁).O | q.down.1 ∈ V}, hφ, hψ, hUo, hq, fun p hp => ⟨hp, trivial⟩,
    fun _ _ => mem_univ _, ?_⟩
  obtain ⟨R, hR⟩ := p1n_isScRetract hA δ h0 hmono hD hG hσ hδ0 hβ r
  have himg : φ '' {q : (Φ₁).O | q.down.1 ∈ V} = p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r ∩ V := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.down.2, hp⟩
    · rintro ⟨hx, hxV⟩
      exact ⟨ULift.up ⟨x, hx⟩, hxV, rfl⟩
  have hRr : (R.restrict hVo).retract = φ '' {q : (Φ₁).O | q.down.1 ∈ V} := by
    rw [ScRetraction.restrict_retract, hR, himg]
  refine (isScSmoothRetractMap_iff_exists ⟨R.restrict hVo, hRr⟩).2
    ⟨fun _ _ => (p1ng1G s h hS h' hS' h1 hN hN' q₀' F _).down.2, R.restrict hVo, hRr, ?_⟩
  have hdom := (R.restrict hVo).isScDomain
  have hmem : ∀ x ∈ (R.restrict hVo).U, R.restrict hVo x ∈
      p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r ∩ V := fun x hx => by
    rw [← himg, ← hRr]; exact mem_image_of_mem _ hx
  have h2 := hF.comp hdom (p1nsi_isScDomain hVo) (R.restrict hVo).isScSmooth
    fun x hx => (hmem x hx).2
  refine IsScSmooth.congr hdom (fun x hx => ?_) h2
  obtain ⟨p, hp, hpx⟩ := himg.symm ▸ hmem x hx
  change F (R.restrict hVo x) =
    (p1ng1G s h hS h' hS' h1 hN hN' q₀' F (φ.symm (R.restrict hVo x))).down.1
  rw [← hpx, φ.symm_apply_apply (mem_univ p)]
  exact (p1ng1G_val s h hS h' hS' h1 hN hN' (hFO _ hp p.down.2)).symm

end Chart

end GWMemoir
