import GWMemoir.P1BunWa2
import GWMemoir.P1TCa11
import GWMemoir.P1BunX19

/-!
# The fibre maps along a lift over a general parameter space

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52), Theorem 2.57 (pp. 57–58) and Theorem 5.1 (pp. 135–147), for the
transitions between the charts at `D₁₂₃` and the corner charts.

* `p1bwtKn`: the parameter `(α_{h₁}(a'), v)` of the shifted neck maps;
* **`p1bwt_exists_tr`**: near `s₀` a lift `GWMemoir.P1tc1Lift` gives the data `GWMemoir.P1bwtTr`: the
  neck maps extended to the whole cylinder, the domain maps `D`, `C` as smooth families, and the
  relations of the maps;
* **`p1bwt_exists_lift`**: the fibre maps along a lift, sc-smooth with their `[1]`-parts near `s₀`,
  with the relation `GWMemoir.P1bxGoal`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory
open GWMemoir.Neck.Trans257

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-- **The parameter of the shifted neck maps**: `(α_{h₁}(a'), v)`. -/
def p1bwtKn {W : Type} (h₁ : ℝ) (p : ℂ × W) : ℂ × W := (h257_α h₁ p.1, p.2)

/-! ## 1. The neck maps on the whole cylinder -/

section NeckL

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The neck maps on the whole cylinder** for the data `GWMemoir.P1tc1Coef`: near `(0, w₀)` they
give the two domain maps on the necks. -/
theorem p1bwt_neckL {w₀ : W} {bf k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ} {Vw : Set W}
    (Co : P1tc1Coef w₀ bf k1 k2 dp dm M Vw) :
    ∃ (h₁ : ℝ) (O : Set (ℂ × W)) (B : Set (ℂ × W)) (N : ℕ)
      (Ψp Ψm : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ), 1 ≤ h₁ ∧ IsOpen O ∧ ((0 : ℂ), w₀) ∈ O ∧
      ContDiffOn ℝ ∞ (p1bwtKn h₁) O ∧ MapsTo (p1bwtKn h₁) O B ∧
      c51_MapHyp B Ψp ∧ c51_MapHyp B Ψm ∧
      (∀ p ∈ B, ∀ x, |(Ψp (p, x)).1 - x.1| ≤ N) ∧ (∀ p ∈ B, ∀ x, |(Ψm (p, x)).1 - x.1| ≤ N) ∧
      ∀ p ∈ O, ‖bf p‖ < 1 / 2 ∧
        (∀ a : ℂ, sdnl_cZ a = Complex.exp (2 * Real.pi * (dm p - dp p)) * sdnl_cZ p.1 → a = bf p) ∧
        (p.1 ≠ 0 → |glLength (bf p) - (glLength p.1 - 2 * h₁)| ≤ 2 * N) ∧
        (∀ s t : ℝ, 0 < s → (p.1 = 0 ∨ (s < glLength p.1 - 2 * h₁ ∧
            s < (glLength p.1 - 2 * h₁) / 2 + 1)) →
          p1Mob (p1ttCf k1 k2 dp p) (zyPS (s + h₁ + 1, t)) =
            zyPS ((Ψp (p1bwtKn h₁ p, (s, t))).1 + 1, (Ψp (p1bwtKn h₁ p, (s, t))).2)) ∧
        ∀ s t : ℝ, s < 0 → (p.1 = 0 ∨ (-(glLength p.1 - 2 * h₁) < s ∧
            -((glLength p.1 - 2 * h₁) / 2 + 1) < s)) →
          p1Mob (p1ttCg k1 k2 dm p) (zyPS (h₁ - s + 1, -t)) =
            zyPS (1 - (Ψm (p1bwtKn h₁ p, (s, t))).1, -(Ψm (p1bwtKn h₁ p, (s, t))).2) := by
  obtain ⟨Kv, hKv, hVK⟩ := Co.cpt
  obtain ⟨Cζ, hCζ0, hCζ⟩ := p1nc_lf_RP_bound ((isCompact_closedBall (0 : ℂ) 1).prod hKv)
    Co.k1_smooth Co.k2_smooth
  have hη := wide257_η_pos
  have hM := Co.M_nonneg
  set h₁ := max (3 * M + 1) (1 + (Cζ + 1) / lift257_η) with hh₁
  have h1 : 1 ≤ h₁ := le_max_of_le_left (by linarith)
  have hh0 : 0 ≤ h₁ := by linarith
  obtain ⟨ε, hε, H⟩ := Co.hyp h₁ (le_max_left _ _)
  have hG : germ257_NFGermDecay (p1tc1Data H) := by
    refine p1tc1_nfGermDecay H hKv hVK hCζ0 hCζ h1 ?_
    have h2 := le_max_right (3 * M + 1) (1 + (Cζ + 1) / lift257_η)
    have : (Cζ + 1) / lift257_η ≤ h₁ - 1 := by linarith
    rw [div_le_iff₀ hη] at this
    linarith
  obtain ⟨B, N, Ψp, Ψm, hB0, K⟩ := p1by_exists_neckL (germ257_nfGerm_of_decay h1 hG)
    (v₀ := w₀) Co.mem le_rfl
  have hερ : ε ≤ h257_ρ h₁ := H.ε_le
  have hgs : ContDiffOn ℝ ∞ (p1bwtKn (W := W) h₁) (tr257_dom ε Vw) :=
    ((h257_contDiffOn_α hh0).comp contDiffOn_fst fun p hp =>
      (show ‖p.1‖ < h257_ρ h₁ from lt_of_lt_of_le hp.1 hερ)).prodMk contDiffOn_snd
  have hdo : IsOpen (tr257_dom ε Vw) :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (H.isOpen_V.preimage continuous_snd)
  refine ⟨h₁, tr257_dom ε Vw ∩ p1bwtKn h₁ ⁻¹' B, B, N, Ψp, Ψm, h1,
    hgs.continuousOn.isOpen_inter_preimage hdo K.mapP.isOpen,
    ⟨⟨by rw [norm_zero]; exact hε, Co.mem⟩, ?_⟩, hgs.mono inter_subset_left, fun p hp => hp.2,
    K.mapP, K.mapM, K.dispP, K.dispM, fun p hp => ?_⟩
  · change (h257_α h₁ 0, w₀) ∈ B
    rw [h257_α_zero]; exact hB0
  obtain ⟨hpd, hpB⟩ := hp
  have hok : h257_Ok h₁ p.1 := h257_ok_of_le hh0 (hpd.1.le.trans hερ)
  have hAα : ((h257_A h₁ (p1bwtKn h₁ p).1, (p1bwtKn h₁ p).2) : ℂ × W) = p :=
    Prod.ext (h257_A_α hh0 hok) rfl
  have hz : (p1bwtKn h₁ p).1 = 0 ↔ p.1 = 0 := h257_α_eq_zero hh0 hok
  have hl : p.1 ≠ 0 → glLength (p1bwtKn h₁ p).1 = glLength p.1 - 2 * h₁ := fun h =>
    h257_len_α hok h
  have hFp : (h257_shift (p1tc1Data H)).Fp (p1bwtKn h₁ p) = fun z =>
      p1ncLfNp k1 k2 dp p (z + h₁) := funext fun z =>
    congrArg (fun p => p1ncLfNp k1 k2 dp p (z + h₁)) hAα
  have hFm : (h257_shift (p1tc1Data H)).Fm (p1bwtKn h₁ p) = fun z =>
      p1ncLfNm k1 k2 dm p (z - h₁) := funext fun z =>
    congrArg (fun p => p1ncLfNm k1 k2 dm p (z - h₁)) hAα
  have hsb : (h257_shift (p1tc1Data H)).b (p1bwtKn h₁ p) = bf p := congrArg bf hAα
  refine ⟨H.b_lt p hpd, fun a ha => p1pm_cZ_injective (ha.trans (H.cb p hpd).symm), fun h => ?_,
    fun s t hs hc => ?_, fun s t hs hc => ?_⟩
  · have h2 := K.len _ hpB fun h0 => h (hz.1 h0)
    rwa [hsb, hl h] at h2
  · have hc' : (p1bwtKn h₁ p).1 = 0 ∨ (s < glLength (p1bwtKn h₁ p).1 ∧
        s < glLength (p1bwtKn h₁ p).1 / 2 + 1) := by
      by_cases h : p.1 = 0
      · exact Or.inl (hz.2 h)
      · right; rw [hl h]; exact hc.resolve_left h
    have e := K.eqP _ hpB (s, t) hs hc'
    rw [hFp] at e
    rw [e]
    exact p1tc1_dom_neck H hpd hs (hc'.imp hz.1 And.left) t
  · have hc' : (p1bwtKn h₁ p).1 = 0 ∨ (-glLength (p1bwtKn h₁ p).1 < s ∧
        -(glLength (p1bwtKn h₁ p).1 / 2 + 1) < s) := by
      by_cases h : p.1 = 0
      · exact Or.inl (hz.2 h)
      · right; rw [hl h]; exact hc.resolve_left h
    have e := K.eqM _ hpB (s, t) hs hc'
    rw [hFm] at e
    rw [e, p1tc1_cg_eq]
    have h2 := p1tc1_dom_neck H.symm hpd (s := -s) (by linarith)
      (hc'.imp hz.1 fun h => by
        change -s < glLength (p1bwtKn h₁ p).1
        linarith [h.1]) (-t)
    rw [show h₁ - s + 1 = (-s + h₁) + 1 by ring]
    refine h2.trans ?_
    have e2 : ((-s : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I + h₁ =
        -((s : ℂ) + (t : ℂ) * Complex.I - h₁) := by push_cast; ring
    have e3 : p1neyRe (fun z => p1ncLfNp k2 k1 (fun q => -dm q) p (z + h₁)) (-s, -t) =
        (-(p1neyRe (fun z => p1ncLfNm k1 k2 dm p (z - h₁)) (s, t)).1,
          -(p1neyRe (fun z => p1ncLfNm k1 k2 dm p (z - h₁)) (s, t)).2) := by
      simp only [p1neyRe, p1ncLfNm]
      rw [e2, Complex.neg_re, Complex.neg_im, neg_neg, neg_neg]
    rw [e3]
    exact congrArg zyPS (Prod.ext (by change -_ + 1 = 1 - _; ring) rfl)

end NeckL

/-! ## 2. The data of a lift -/

section Lift

variable (C : NTChart sphTree2 ntCentre2)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono)
  {Bt : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck Bt)
  (hDB : P1NDense hB C.δ C.h0 C.hmono) (hGC : GlueCharts Bt) (hσD : P1NSigDisc Bt)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}

set_option hygiene false in
local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "EB" => p1NEuSc hB C.δ C.h0 C.hmono hDB
set_option hygiene false in
local notation "SS" => (parDom V W) 0

/-- The domain map of the first sphere as a diffeomorphism. -/
def p1bwtD (κ : ℂ × P1tcW) : S2D := p1bxMd (p1ttCf p1tcK1 p1tcK2 p1tcDp κ)

/-- The domain map of the second sphere as a diffeomorphism. -/
def p1bwtC (κ : ℂ × P1tcW) : S2D := p1bxMd (p1ttCg p1tcK1 p1tcK2 p1tcDm κ)

lemma p1bwtD_apply (κ : ℂ × P1tcW) (y : S2) : p1bwtD κ y = p1tcD κ y := rfl

lemma p1bwtC_apply (κ : ℂ × P1tcW) (y : S2) : p1bwtC κ y = p1tcC κ y := rfl

variable {m : ℂ → Fin 3 → ℂ} {c c' : p1Conf3} {N₂ : Set (EB 0)} {a : SS → ℂ} {x : SS → EA 0}
  {w : SS → Fin 3 → ℂ} {s₀ : SS} {x₀' : EB 0} {e f : p1Conf3} {K₀ : ℂ} {V₁ : Set SS}
  {P : SS → ℂ × P1tcW} {K : SS → ℂ} {X : SS → EB 0}

/-- **A lift gives the data `P1bwtTr`** near `s₀`. -/
theorem p1bwt_exists_tr (L : P1tc1Lift hA hD hB hDB hGC hσD isCutoff_stdCutoff m c c' N₂ a x w s₀
      x₀' e f K₀ V₁ P K X)
    (has : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) V₁ a)
    (hxs : IsScSmooth (E := parDom V W) (F := EA) V₁ x) :
    ∃ (h₁ : ℝ) (G : Set SS) (B : Set (ℂ × P1tcW)) (N : ℕ)
      (Ψp Ψm : (ℂ × P1tcW) × (ℝ × ℝ) → ℝ × ℝ), s₀ ∈ G ∧ G ⊆ V₁ ∧
      P1bwtTr C hA hD hB hDB G a (fun s => (P s).1) x X (p1bxTg c c') (p1ttLa p1tcK1 p1tcK2)
        p1bwtD p1bwtC (fun p => p1tcD p.1 p.2) (fun p => p1tcC p.1 p.2) P
        (fun s => p1bwtKn h₁ (P s)) B N h₁ Ψp Ψm := by
  obtain ⟨M, Vw, Co, -⟩ := L.neck
  obtain ⟨h₁, O, B, N, Ψp, Ψm, h1, hO, hO0, hKs, hKm, hmp, hmm, hdp, hdm, HO⟩ := p1bwt_neckL Co
  obtain ⟨q1, q2, q3, q4⟩ := p1tc_smooth
  obtain ⟨hLo, hcf, hcg⟩ := p1tt_families q1 q2 q3 q4
  have hPc : ContinuousOn P V₁ := L.par_smooth.isSc1.isSc0.continuousOn_base
  set G : Set SS := V₁ ∩ P ⁻¹' O with hG
  have hGo : IsOpen G := hPc.isOpen_inter_preimage L.isOpen hO
  have hGd : IsScDomain (parDom V W) G := (relOpen_of_isOpen hGo).isScDomain
  have hGV : G ⊆ V₁ := inter_subset_left
  have hOd : IsScDomain (ScBanach.const (ℂ × P1tcW)) O := (relOpen_of_isOpen hO).isScDomain
  have hl' : ∀ s ∈ G, ‖(P s).1‖ < 1 / 2 := fun s hs =>
    (L.fst_lt s (hGV hs)).trans_le (saA1_le_half hGC)
  have hab : ∀ s ∈ G, a s = p1tcB (P s) := fun s hs =>
    (HO (P s) hs.2).2.1 (a s) (L.par_eq s (hGV hs))
  have hl : ∀ s ∈ G, ‖a s‖ < 1 / 2 := fun s hs => by
    rw [hab s hs]; exact (HO (P s) hs.2).1
  have hz : ∀ s ∈ G, (P s).1 = 0 ↔ a s = 0 := fun s hs => (L.zero_iff s (hGV hs)).symm
  have hconj : ∀ s ∈ G, a s ≠ 0 → ∀ y, p1tcC (P s) y =
      t4kI (a s) (p1tcD (P s) (t4kI (P s).1 y)) := fun s hs h0 y => by
    have hb := p1bx11_mem (hl s hs) h0
    have hb' := p1bx11_mem (hl' s hs) fun h => h0 ((hz s hs).1 h)
    rw [p1bx19_I hb' y]
    have h2 := L.conj s (hGV hs) h0 y
    have e1 : ∀ {b : ℂ}, b ∈ t4kΛ → ∀ y, p1ng1Inv (nodeSa_c b) y = t4kI b y := fun {b} hb y => by
      rw [p1bx19_I hb y, sdnl_cZ_eq hb.1]
    rw [e1 hb', e1 hb] at h2
    rw [← p1bx19_I hb' y, h2, t4kI_invol hb]
  refine ⟨h₁, G, B, N, Ψp, Ψm, ⟨L.mem, ?_⟩, hGV, ?_⟩
  · have e : P s₀ = ((0 : ℂ), (P s₀).2) := Prod.ext L.par_base rfl
    change P s₀ ∈ O
    rw [e]; exact hO0
  exact
  { isOpen := hGo
    a_smooth := has.of_subset hGd hGV
    a'_smooth := by
      have h2 : IsScSmooth (E := ScBanach.const (ℂ × P1tcW)) (F := ScBanach.const ℂ) univ
          (Prod.fst : ℂ × P1tcW → ℂ) :=
        isScSmooth_of_contDiffOn_const_finiteDim (isScDomain_univ _) contDiff_fst.contDiffOn
      exact IsScSmooth.comp hGd (isScDomain_univ _) h2 (L.par_smooth.of_subset hGd hGV)
        fun s hs => trivial
    smooth := hxs.of_subset hGd hGV
    smooth' := L.smooth.of_subset hGd hGV
    neck :=
    { one_le := h1
      maps := fun s hs => hKm hs.2
      mapP := hmp
      mapM := hmm
      dispP := hdp
      dispM := hdm
      lt_half := hl
      lt_half' := hl'
      zero_iff := hz
      len := fun s hs h => by
        rw [hab s hs]; exact (HO (P s) hs.2).2.2.1 fun h0 => h ((hz s hs).1 h0)
      main := fun s hs r t hr hc =>
        (HO (P s) hs.2).2.2.2.1 r t hr (hc.imp (hz s hs).2 id)
      ghost := fun s hs r t hr hc =>
        (HO (P s) hs.2).2.2.2.2 r t hr (hc.imp (hz s hs).2 id) }
    κn_smooth := by
      have h2 : IsScSmooth (E := ScBanach.const (ℂ × P1tcW)) (F := ScBanach.const (ℂ × P1tcW)) O
          (p1bwtKn h₁) := isScSmooth_of_contDiffOn_const_finiteDim hOd hKs
      exact IsScSmooth.comp hGd hOd h2 (L.par_smooth.of_subset hGd hGV) fun s hs => hs.2
    κf_smooth := L.par_smooth.of_subset hGd hGV
    Λ_open := hLo
    maps := fun s hs => L.la s (hGV hs)
    Nd_smooth := fun κ hκ y => p1bv_cmdAt_mob (I := 𝓘(ℝ, ℂ × P1tcW).prod 𝓘(ℝ, E2))
      (f := fun p : (ℂ × P1tcW) × S2 => p1ttCf p1tcK1 p1tcK2 p1tcDp p.1)
      (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × P1tcW)) (g := p1ttCf p1tcK1 p1tcK2 p1tcDp)
        (f := Prod.fst) (κ, y) (hcf κ hκ) contMDiffAt_fst) contMDiffAt_snd
    Nc_smooth := fun κ hκ y => p1bv_cmdAt_mob (I := 𝓘(ℝ, ℂ × P1tcW).prod 𝓘(ℝ, E2))
      (f := fun p : (ℂ × P1tcW) × S2 => p1ttCg p1tcK1 p1tcK2 p1tcDm p.1)
      (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × P1tcW)) (g := p1ttCg p1tcK1 p1tcK2 p1tcDm)
        (f := Prod.fst) (κ, y) (hcg κ hκ) contMDiffAt_fst) contMDiffAt_snd
    Nd_eq := fun _ _ _ => rfl
    Nc_eq := fun _ _ _ => rfl
    holD := fun _ _ => p1bxMd_holo _
    holC := fun _ _ => p1bxMd_holo _
    relP := fun s hs z _ => by
      by_cases h0 : a s = 0
      · rw [p1bxMP, if_pos ((hz s hs).2 h0), p1bxMP, if_pos h0]
        exact L.rel_zero_main s (hGV hs) h0 z
      · rw [p1bxMP, if_neg fun h => h0 ((hz s hs).1 h), p1bxMP, if_neg h0]
        exact L.rel_ne s (hGV hs) h0 z
    relM := fun s hs z _ => by
      by_cases h0 : a s = 0
      · rw [p1bxMM, if_pos ((hz s hs).2 h0), p1bxMM, if_pos h0]
        exact L.rel_zero_ghost s (hGV hs) h0 z
      · have hb := p1bx11_mem (hl s hs) h0
        rw [p1bxMM, if_neg fun h => h0 ((hz s hs).1 h), p1bxMM, if_neg h0]
        have e : t4kI (a s) (p1bwtC (P s) z) = p1tcD (P s) (t4kI (P s).1 z) := by
          rw [p1bwtC_apply, hconj s hs h0 z, t4kI_invol hb]
        rw [e]
        exact L.rel_ne s (hGV hs) h0 _
    conj := hconj }

end Lift

/-! ## 3. The fibre maps along a lift -/

/-- **The fibre maps along a lift**: there is `ε > 0` such that for every lift between two atlases
whose sections at `s₀` are within `ε` of `(id, e₂)` in `C⁰`, with a reading `≤ 1/8` at the neck of
the source, there are fibre maps near `s₀`, sc-smooth with their `[1]`-parts, which correspond to
the pull-back of the hat glued forms. -/
theorem p1bwt_exists_lift (C : NTChart sphTree2 ntCentre2) (hC1 : ∀ o, C.A.s0 o = 1)
    {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
    {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
    (hD : P1NDense hA C.δ C.h0 C.hmono) (hGA : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
    {Bt : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck Bt)
    (hDB : P1NDense hB C.δ C.h0 C.hmono) (hGC : GlueCharts Bt) (hσD : P1NSigDisc Bt)
    (hsB : ∀ j, Bt.s0 j = 1) (hδ : ∀ m, C.δ m < 2 * Real.pi) :
    ∃ ε > 0, ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      {W : ScBanach} {m : ℂ → Fin 3 → ℂ} {c c' : p1Conf3}
      {N₂ : Set ((p1NEuSc hB C.δ C.h0 C.hmono hDB) 0)} {a : (parDom V W) 0 → ℂ}
      {x : (parDom V W) 0 → (p1NEuSc hA C.δ C.h0 C.hmono hD) 0}
      {w : (parDom V W) 0 → Fin 3 → ℂ} {s₀ : (parDom V W) 0}
      {x₀' : (p1NEuSc hB C.δ C.h0 C.hmono hDB) 0} {e f : p1Conf3} {K₀ : ℂ}
      {V₁ : Set ((parDom V W) 0)} {P : (parDom V W) 0 → ℂ × P1tcW} {K : (parDom V W) 0 → ℂ}
      {X : (parDom V W) 0 → (p1NEuSc hB C.δ C.h0 C.hmono hDB) 0}
      (_ : P1tc1Lift hA hD hB hDB hGC hσD isCutoff_stdCutoff m c c' N₂ a x w s₀ x₀' e f K₀ V₁
        P K X)
      (_ : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) V₁ a)
      (_ : IsScSmooth (E := parDom V W) (F := p1NEuSc hA C.δ C.h0 C.hmono hD) V₁ x)
      (_ : a s₀ = 0) (_ : P1bwtC0 hA C.δ C.h0 C.hmono hD (x s₀) ε)
      (_ : P1bwtNk hA C.δ C.h0 C.hmono hD (x s₀) (1 / 8))
      (_ : P1bwtC0 hB C.δ C.h0 C.hmono hDB (X s₀) ε),
      ∃ (G' : Set ((parDom V W) 0)) (T : (parDom V W) 0 → (ntFib C) 0 →L[ℝ] (ntFib C) 0),
        IsOpen G' ∧ s₀ ∈ G' ∧ G' ⊆ V₁ ∧
        P1BvFib (V := V) (W := W) (X := ntFib C) (Y := ntFib C) G' T ∧
        ∀ q ∈ G', ‖a q‖ < 1 / 2 ∧ ‖(P q).1‖ < 1 / 2 ∧
          (a q = 0 → p1tcD (P q) (pt 2) = pt 2 ∧ p1tcC (P q) (pt 2) = pt 2) ∧
          ∀ w, P1bxGoal C (p1bxTg c c') (p1bwtD (P q)) (p1bwtC (P q)) (a q) (P q).1
            (p1NEta hA C.δ C.h0 C.hmono hD (x q)) (p1NEta hB C.δ C.h0 C.hmono hDB (X q)) w
            (T q w) := by
  obtain ⟨ε₁, hε₁, r₁, hr₁, -, H₁⟩ := p1bwt_exists_rad hA C.δ C.h0 C.hmono hD hGA hs1 As
  obtain ⟨ε₂, hε₂, r₂, hr₂, -, H₂⟩ := p1bwt_exists_rad hB C.δ C.h0 C.hmono hDB hGC hsB As
  obtain ⟨b₀, hbs, hb₀, -⟩ := p1ng1_exists_bg hA C.δ C.h0 C.hmono (hs1 _) (hs1 _) hδ
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro V _ _ _ W m c c' N₂ a x w s₀ x₀' e f K₀ V₁ P K X L has hxs h0 hc hn hc'
  have mono1 : P1bwtC0 hA C.δ C.h0 C.hmono hD (x s₀) ε₁ :=
    ⟨fun y => (hc.1 y).trans_le (min_le_left _ _), fun y => (hc.2 y).trans_le (min_le_left _ _)⟩
  have mono2 : P1bwtC0 hB C.δ C.h0 C.hmono hDB (X s₀) ε₂ :=
    ⟨fun y => (hc'.1 y).trans_le (min_le_right _ _),
      fun y => (hc'.2 y).trans_le (min_le_right _ _)⟩
  obtain ⟨h₁, G, B, N, Ψp, Ψm, hsG, hGV, H⟩ := p1bwt_exists_tr C hA hD hB hDB hGC hσD L has hxs
  have R1 : P1bwtRad hA C.δ C.h0 C.hmono hD As (x s₀) (min r₁ r₂) := fun b hb hbr =>
    H₁ _ mono1 b hb (hbr.trans_le (min_le_left _ _))
  have R2 : P1bwtRad hB C.δ C.h0 C.hmono hDB As (X s₀) (min r₁ r₂) := fun b hb hbr =>
    H₂ _ mono2 b hb (hbr.trans_le (min_le_right _ _))
  obtain ⟨G', T, hG', hu, hGG, hT, HT⟩ := p1bwt_exists C hC1 hAs hA hD hGA hs1 hB hDB hGC hsB H
    hb₀ hbs (lt_min hr₁ hr₂) hsG h0 R1 R2
    (p1bwt_smN_near hA C.δ C.h0 C.hmono hD (fun j => (hs1 j).ge) hn)
  exact ⟨G', T, hG', hu, hGG.trans hGV, hT, fun q hq => ⟨H.neck.lt_half q (hGG hq),
    H.neck.lt_half' q (hGG hq), fun h => ⟨H.fixD (hGG hq) h, H.fixC (hGG hq) h⟩, HT q hq⟩⟩

end GWMemoir
