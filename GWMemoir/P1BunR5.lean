import GWMemoir.P1BunR4
import GWMemoir.P1NCa21

/-!
# The lifts near one node and the data of the fibre maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.57, p. 61),
§4 (pp. 101–121) and Theorem 1.12.  A lift `P1ncLift` relates the maps `V_s ∘ S_c`, `u_s` on the two
spheres of a chart near a map with one node to those of another chart.  If `x(s)`, `x'(s)` are
sections on two spheres with the maps `V_s ∘ S_c`, `V'_s ∘ S_{c'}` near `e₂` and `u_s`, `u'_s` on the
second sphere, then the domain maps fulfil the conditions `P1brcTr`.

* **`p1brc_exists_tr`**: the data `P1brcTr` near `s₀`, with the relation of the glued maps on the
  whole sphere, the conjugation of the domain maps by the gluing, and a height `H_r < 1` above which
  the domain map of the first sphere stays at height `≥ 399/400`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-- **The complement of the sets of height `< t`** is small near `e₂`: a jointly continuous family of
maps fixing `e₂` at `κ₀` keeps the points of height `≥ H`, `H < 1`, near `κ₀`, at height `> t`. -/
lemma p1brc5_high {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {Nf : P × S2 → S2} {κ₀ : P}
    (hc : ContinuousAt Nf (κ₀, (pt 2 : S2))) (hfix : Nf (κ₀, (pt 2 : S2)) = pt 2) {t : ℝ}
    (ht : t < 1) : ∃ H < 1, ∀ᶠ κ in 𝓝 κ₀, ∀ z, H ≤ p1nsHt z → t < p1nsHt (Nf (κ, z)) := by
  have h1 : ∀ᶠ p in 𝓝 (κ₀, (pt 2 : S2)), t < p1nsHt (Nf p) :=
    ((contMDiff_p1nsHt.continuous.continuousAt).comp hc).eventually
      (lt_mem_nhds (by
        change t < p1nsHt (Nf (κ₀, pt 2))
        rw [hfix, p1nsHt_pt2]; exact ht))
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1 h1
  obtain ⟨B', hB'B, hB'o, hB'2⟩ := mem_nhds_iff.1 hB
  have hK : IsCompact B'ᶜ := hB'o.isClosed_compl.isCompact
  obtain ⟨H, hH, hHB⟩ : ∃ H < (1 : ℝ), ∀ z ∈ B'ᶜ, p1nsHt z < H := by
    rcases B'ᶜ.eq_empty_or_nonempty with he | hne
    · exact ⟨0, one_pos, fun z hz => by rw [he] at hz; exact absurd hz (notMem_empty z)⟩
    · obtain ⟨z₀, hz₀, hmax⟩ := hK.exists_isMaxOn hne contMDiff_p1nsHt.continuous.continuousOn
      have h2 : p1nsHt z₀ < 1 := by
        by_contra hc'
        have h3 : z₀ = pt 2 := p1bx17_eq_pt2 fun T => (p1nnHs_lt_one T).le.trans (not_lt.1 hc')
        exact hz₀ (h3 ▸ hB'2)
      obtain ⟨H, h3, h4⟩ := exists_between h2
      exact ⟨H, h4, fun z hz => (hmax hz).trans_lt h3⟩
  refine ⟨H, hH, ?_⟩
  filter_upwards [hA] with κ hκ z hz
  have hzB : z ∈ B' := by
    by_contra hc'; exact absurd (hHB z hc') (not_lt.2 hz)
  exact hAB (mk_mem_prod hκ (hB'B hzB))

section Lift

variable (C : NTChart sphTree2 ntCentre2)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono)
  {Bt : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck Bt)
  (hDB : P1NDense hB C.δ C.h0 C.hmono)
  {Vp : Type} [NormedAddCommGroup Vp] [NormedSpace ℝ Vp] [FiniteDimensional ℝ Vp] {Wp : ScBanach}

set_option hygiene false in
local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "ηA" => p1NEta hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "EB" => p1NEuSc hB C.δ C.h0 C.hmono hDB
set_option hygiene false in
local notation "ηB" => p1NEta hB C.δ C.h0 C.hmono hDB
set_option hygiene false in
local notation "SS" => (parDom Vp Wp) 0

variable {κ κ' : p1Conf3} {U : Set SS} {s₀ : SS} {a c : SS → ℂ} {V u : SS → S2 → S2}
  {e f : p1Conf3} {c₀' : ℂ} {P : SS → ℂ × P1tcW} {c' : SS → ℂ} {V' u' : SS → S2 → S2}
  {x : SS → (EA) 0} {x' : SS → (EB) 0}

/-- **The data `P1brcTr` of a lift near one node.** -/
theorem p1brc_exists_tr (L : P1ncLift (S := parDom Vp Wp) κ κ' U s₀ a c V u e f c₀' P c' V' u')
    (ha0 : a s₀ = 0) (has : IsScSmooth (E := parDom Vp Wp) (F := ScBanach.const ℂ) U a)
    (hxs : IsScSmooth (E := parDom Vp Wp) (F := EA) U x)
    (hxs' : IsScSmooth (E := parDom Vp Wp) (F := EB) U x')
    (hl : ∀ s ∈ U, ∀ y : S2, 399 / 400 ≤ p1nsHt y →
      p1bxPre (ηA (x s)) (Sum.inl y) = P1ncPair (V s) (u s) (c s) (Sum.inl y))
    (hr : ∀ s ∈ U, ∀ y : S2,
      p1bxPre (ηA (x s)) (Sum.inr y) = P1ncPair (V s) (u s) (c s) (Sum.inr y))
    (hl' : ∀ s ∈ U, ∀ y : S2, 399 / 400 ≤ p1nsHt y →
      p1bxPre (ηB (x' s)) (Sum.inl y) = P1ncPair (V' s) (u' s) (c' s) (Sum.inl y))
    (hr' : ∀ s ∈ U, ∀ y : S2,
      p1bxPre (ηB (x' s)) (Sum.inr y) = P1ncPair (V' s) (u' s) (c' s) (Sum.inr y)) :
    ∃ (h₁ : ℝ) (G : Set SS) (B : Set (ℂ × P1tcW)) (N : ℕ)
      (Ψp Ψm : (ℂ × P1tcW) × (ℝ × ℝ) → ℝ × ℝ) (Hr : ℝ), s₀ ∈ G ∧ G ⊆ U ∧ Hr < 1 ∧
      P1brcTr C hA hD hB hDB G a (fun s => (P s).1) x x' (p1bxTg κ κ') (p1ttLa p1tcK1 p1tcK2)
        p1bwtD p1bwtC (fun p => p1tcD p.1 p.2) (fun p => p1tcC p.1 p.2) P
        (fun s => p1bwtKn h₁ (P s)) B N h₁ Ψp Ψm Hr ∧
      (∀ s ∈ G, ∀ z, Hr ≤ p1nsHt z → 399 / 400 ≤ p1nsHt (p1bwtD (P s) z)) ∧
      (∀ s ∈ G, ∀ z, p1bucPm (P s).1 (P1ncPair (V' s) (u' s) (c' s)) z =
        (p1bxTg κ κ').φ (p1bucPm (a s) (P1ncPair (V s) (u s) (c s)) (p1bwtD (P s) z))) ∧
      ∀ s ∈ G, a s ≠ 0 → ∀ y, p1bwtC (P s) y = t4kI (a s) (p1bwtD (P s) (t4kI (P s).1 y)) := by
  obtain ⟨w, hd⟩ := L.dom
  obtain ⟨h₁, O, B, N, Ψp, Ψm, h1, hO, hO0, hKs, hKm, hmp, hmm, hdp, hdm, HO⟩ :=
    p1bwt_neckL (p1tc1_coef (P s₀).2)
  obtain ⟨q1, q2, q3, q4⟩ := p1tc_smooth
  obtain ⟨hLo, hcf, hcg⟩ := p1tt_families q1 q2 q3 q4
  have hU := hd.isOpen
  have hP0 : P s₀ = ((0 : ℂ), (P s₀).2) := Prod.ext hd.P_zero rfl
  have hPc : ContinuousOn P U := hd.P_smooth.isSc1.isSc0.continuousOn_base
  have hNd : ∀ κ ∈ p1ttLa p1tcK1 p1tcK2, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ × P1tcW).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun p : (ℂ × P1tcW) × S2 => p1tcD p.1 p.2) (κ, y) := fun κ hκ y =>
    p1bv_cmdAt_mob (I := 𝓘(ℝ, ℂ × P1tcW).prod 𝓘(ℝ, E2))
      (f := fun p : (ℂ × P1tcW) × S2 => p1ttCf p1tcK1 p1tcK2 p1tcDp p.1)
      (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × P1tcW)) (g := p1ttCf p1tcK1 p1tcK2 p1tcDp)
        (f := Prod.fst) (κ, y) (hcf κ hκ) contMDiffAt_fst) contMDiffAt_snd
  have hfix : p1tcD (P s₀) (pt 2) = pt 2 := p1tt_cf_zero_at hd.P_zero
  obtain ⟨Hr₁, hHr₁, hev⟩ := p1brc5_high (Nf := fun p : (ℂ × P1tcW) × S2 => p1tcD p.1 p.2)
    (hNd _ (hd.P_la s₀ hd.mem) (pt 2)).continuousAt hfix (by norm_num : (399 / 400 : ℝ) < 1)
  set Hr := max Hr₁ (399 / 400) with hHr
  have hHr1 : Hr < 1 := max_lt hHr₁ (by norm_num)
  obtain ⟨O₂, hO₂s, hO₂, hO₂0⟩ := mem_nhds_iff.1 hev
  obtain ⟨Sr, hSr⟩ := p1brc2_high hHr1
  obtain ⟨ε, hε, hεS⟩ := p1bx17_small_b Sr
  set O₃ : Set (ℂ × P1tcW) := O ∩ (O₂ ∩ {p | ‖p.1‖ < min ε (1 / 2)}) with hO₃
  have hO₃o : IsOpen O₃ := hO.inter (hO₂.inter
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const))
  set G : Set SS := U ∩ P ⁻¹' O₃ with hG
  have hGo : IsOpen G := hPc.isOpen_inter_preimage hU hO₃o
  have hGd : IsScDomain (parDom Vp Wp) G := (relOpen_of_isOpen hGo).isScDomain
  have hGV : G ⊆ U := inter_subset_left
  have hOd : IsScDomain (ScBanach.const (ℂ × P1tcW)) O := (relOpen_of_isOpen hO).isScDomain
  have hla' : ∀ s ∈ G, ‖(P s).1‖ < 1 / 2 := fun s hs => hs.2.2.2.trans_le (min_le_right _ _)
  have hla : ∀ s ∈ G, ‖a s‖ < 1 / 2 := fun s hs => by
    rw [← hd.P_B s (hGV hs)]; exact (HO (P s) hs.2.1).1
  have hz : ∀ s ∈ G, (P s).1 = 0 ↔ a s = 0 := fun s hs => (hd.zero s (hGV hs)).symm
  have hDh : ∀ s ∈ G, ∀ z, Hr ≤ p1nsHt z → 399 / 400 ≤ p1nsHt (p1bwtD (P s) z) := fun s hs z hz =>
    (hO₂s hs.2.2.1 z ((le_max_left _ _).trans hz)).le
  have hconj : ∀ s ∈ G, a s ≠ 0 → ∀ y, p1tcC (P s) y =
      t4kI (a s) (p1tcD (P s) (t4kI (P s).1 y)) := fun s hs h0 y => by
    have hb := p1bx11_mem (hla s hs) h0
    have hb' := p1bx11_mem (hla' s hs) fun h => h0 ((hz s hs).1 h)
    rw [p1bx19_I hb' y]
    have h2 := L.conj (hGV hs) h0 y
    have e1 : ∀ {b : ℂ}, b ∈ t4kΛ → ∀ y, p1ng1Inv (nodeSa_c b) y = t4kI b y := fun {b} hb y => by
      rw [p1bx19_I hb y, sdnl_cZ_eq hb.1]
    rw [e1 hb', e1 hb] at h2
    rw [← p1bx19_I hb' y, h2, t4kI_invol hb]
  have hrel : ∀ s ∈ G, ∀ z, p1bucPm (P s).1 (P1ncPair (V' s) (u' s) (c' s)) z =
      (p1bxTg κ κ').φ (p1bucPm (a s) (P1ncPair (V s) (u s) (c s)) (p1bwtD (P s) z)) :=
    fun s hs z => by
      by_cases h0 : a s = 0
      · rw [p1buc6_Pm0 ((hz s hs).2 h0), p1buc6_Pm0 h0, p1ncPair_inl, p1ncPair_inl,
          ((L.rel s (hGV hs)).zero h0).1, hd.scale (hGV hs)]
        rfl
      · rw [p1buc6_Pm1 fun h => h0 ((hz s hs).1 h), p1buc6_Pm1 h0]
        exact (L.rel s (hGV hs)).ne h0 z
  have hP : ∀ s ∈ G, ∀ z, Hr ≤ p1nsHt z → p1bxMP (P s).1 (ηB (x' s)) z =
      (p1bxTg κ κ').φ (p1bxMP (a s) (ηA (x s)) (p1bwtD (P s) z)) := fun s hs z hh => by
    rw [p1buc6_MP, p1buc6_MP,
      p1buc6_mcongr (hla' s hs) (hl' s (hGV hs) z ((le_max_right _ _).trans hh))
        fun _ _ => hr' s (hGV hs) _,
      p1buc6_mcongr (hla s hs) (hl s (hGV hs) _ (hDh s hs z hh)) fun _ _ => hr s (hGV hs) _]
    exact hrel s hs z
  refine ⟨h₁, G, B, N, Ψp, Ψm, Hr, ⟨hd.mem, ?_, ?_, ?_⟩, hGV, hHr1, ?_, hDh, hrel, hconj⟩
  · rw [hP0]; exact hO0
  · exact hO₂0
  · change ‖(P s₀).1‖ < _
    rw [hd.P_zero, norm_zero]; exact lt_min hε (by norm_num)
  exact
  { isOpen := hGo
    a_smooth := has.of_subset hGd hGV
    a'_smooth := by
      have h2 : IsScSmooth (E := ScBanach.const (ℂ × P1tcW)) (F := ScBanach.const ℂ) univ
          (Prod.fst : ℂ × P1tcW → ℂ) :=
        isScSmooth_of_contDiffOn_const_finiteDim (isScDomain_univ _) contDiff_fst.contDiffOn
      exact IsScSmooth.comp hGd (isScDomain_univ _) h2 (hd.P_smooth.of_subset hGd hGV)
        fun s hs => trivial
    smooth := hxs.of_subset hGd hGV
    smooth' := hxs'.of_subset hGd hGV
    neck :=
    { one_le := h1
      maps := fun s hs => hKm hs.2.1
      mapP := hmp
      mapM := hmm
      dispP := hdp
      dispM := hdm
      lt_half := hla
      lt_half' := hla'
      zero_iff := hz
      len := fun s hs h => by
        have h5 := (HO (P s) hs.2.1).2.2.1 fun h0 => h ((hz s hs).1 h0)
        rwa [hd.P_B s (hGV hs)] at h5
      main := fun s hs r t hr hc =>
        (HO (P s) hs.2.1).2.2.2.1 r t hr (hc.imp (hz s hs).2 id)
      ghost := fun s hs r t hr hc =>
        (HO (P s) hs.2.1).2.2.2.2 r t hr (hc.imp (hz s hs).2 id) }
    κn_smooth := by
      have h2 : IsScSmooth (E := ScBanach.const (ℂ × P1tcW)) (F := ScBanach.const (ℂ × P1tcW)) O
          (p1bwtKn h₁) := isScSmooth_of_contDiffOn_const_finiteDim hOd hKs
      exact IsScSmooth.comp hGd hOd h2 (hd.P_smooth.of_subset hGd hGV) fun s hs => hs.2.1
    κf_smooth := hd.P_smooth.of_subset hGd hGV
    Λ_open := hLo
    maps := fun s hs => hd.P_la s (hGV hs)
    Nd_smooth := hNd
    Nc_smooth := fun κ hκ y => p1bv_cmdAt_mob (I := 𝓘(ℝ, ℂ × P1tcW).prod 𝓘(ℝ, E2))
      (f := fun p : (ℂ × P1tcW) × S2 => p1ttCg p1tcK1 p1tcK2 p1tcDm p.1)
      (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × P1tcW)) (g := p1ttCg p1tcK1 p1tcK2 p1tcDm)
        (f := Prod.fst) (κ, y) (hcg κ hκ) contMDiffAt_fst) contMDiffAt_snd
    Nd_eq := fun _ _ _ => rfl
    Nc_eq := fun _ _ _ => rfl
    holD := fun _ _ => p1bxMd_holo _
    holC := fun _ _ => p1bxMd_holo _
    relP := fun s hs z _ hh => hP s hs z hh
    relM := fun s hs z hW => by
      by_cases h0 : a s = 0
      · rw [p1bxMM, if_pos ((hz s hs).2 h0), p1bxMM, if_pos h0, hr' s (hGV hs), hr s (hGV hs)]
        exact ((L.rel s (hGV hs)).zero h0).2 z
      · have h0' : (P s).1 ≠ 0 := fun h => h0 ((hz s hs).1 h)
        have hb := p1bx11_mem (hla s hs) h0
        have hy : Hr ≤ p1nsHt (t4kI (P s).1 z) := by
          by_contra hc'
          exact hW.resolve_left h0' ((hεS (P s).1 ⟨h0', hla' s hs⟩
            (hs.2.2.2.trans_le (min_le_left _ _))).1 _ ((not_le.1 hc').le.trans hSr))
        have h3 := hP s hs _ hy
        rw [p1bxMP, if_neg h0', p1bxMP, if_neg h0] at h3
        rw [p1bxMM, if_neg h0', p1bxMM, if_neg h0]
        have e : t4kI (a s) (p1bwtC (P s) z) = p1tcD (P s) (t4kI (P s).1 z) := by
          rw [p1bwtC_apply, hconj s hs h0 z, t4kI_invol hb]
        rw [e]
        exact h3 }

end Lift

end GWMemoir
