import GWMemoir.P1Prop9
import GWMemoir.P1TSmFin1

/-!
# Theorem 3.22 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: the field `smAt` at the charts `T_j`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (the chart
family is Hausdorff and proper), for the family `P1GData2` and the field `smAt` of `P1G2Proper`
(`GWMemoir.P1Glob2T3`) at the charts `T_j` at `D₁₂₃`; the analogue of `GWMemoir.P1Prop8` and
`GWMemoir.P1Prop9` with the two parameters `(a, κ)`.

* `p1prop10_exists_aOf`: the parameters `(a, κ)` near a chart point of the smooth chart at which
  the two marked point conditions hold, with their uniqueness near `(a₀, κ₁)`;
* `p1prop10_T_near_zero`: bubbling at `T_j` uniformly near a parameter `κ_*`;
* `p1prop10_mem_of_lim`: if `p_n` lie in the overlap, `τ(p_n) → z₀`, `a_n → a₀ ≠ 0` with `|a₀|`
  below the bounds of the cut set, `κ_n → κ₁ ∈ Λ₀` and `‖η_n‖ ≤ r'' < r`, then `z₀ = τ(q)` for a
  point `q` of the overlap (the construction of `p1tfi_amb` at `z₀`, with the margin from
  `p1prop8_margin_lb` along the sequence);
* **`p1prop10_smAt_T`**: the field `smAt` at `T_j` and every point `o`.  For
  `U = {‖a‖ < A'', |κ - κ_o| < ε/2, ‖η‖ < r''}` and `q_n → q` with `Ψ_sm(q_n) ≅ T(p_n)`,
  `p_n ∈ U`, a subsequence has `(a_n, κ_n) → (a', κ')` with `κ' ∈ Λ₀`; `a' ≠ 0` by
  `p1prop10_T_near_zero`, and `q = τ(p)` by `p1prop10_mem_of_lim`;
* **`p1prop10_exists_cover_smAt`**: for every number `nT` of charts at `D₁₂₃` a covering family
  with the field `ends` of `P1G2Proper` and the field `smAt` at every chart `N_{s,j}` and `T_j`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- `(a, κ) ↦ Θ_T(a, κ)⁻¹(y)` is continuous at every `(a, κ)` with `0 < |a| < 1/2` and
`P1TripLam λ κ`. -/
lemma p1prop10_continuousAt_thi (l : ℂ) {u : ℂ × ℂ} (hu : u ∈ p1tvΛ l) (y : S2) :
    ContinuousAt (fun v : ℂ × ℂ => p1tsThi l v.1 v.2 y) u := by
  have h := (contMDiffAt_p1tsThif l hu.1 hu.2 y).continuousAt.comp
    (f := fun v : ℂ × ℂ => ((v.1, v.2, y) : ℂ × ℂ × S2))
    ((continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousAt)
  refine h.congr ?_
  filter_upwards [(isOpen_p1tvΛ l).mem_nhds hu] with v hv
  exact (p1tsThi_eq_f l hv.1 v.2 y).symm

section AOf

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (l : ℂ) (c p₀ : p1Conf3)

set_option quotPrecheck false in
local notation "EX" => (ScBanach.const (E2 × E2 × E2)).prod (p1H0 hAs δs h0s hmonos)

/-- The two marked point conditions at a chart point `x` for the parameters `(a, κ)`. -/
def P1prop10Mk (x : EX 0) (u : ℂ × ℂ) : Prop :=
  p1Mob (p1nsiCf p₀ x.1) (p1SmEx (p1H0Sec hAs δs h0s hmonos x.2.1)
      (p1tsThi l u.1 u.2 (pt 0))) = p1Mob c (pt 0) ∧
    p1Mob (p1nsiCf p₀ x.1) (p1SmEx (p1H0Sec hAs δs h0s hmonos x.2.1)
      (p1tsThi l u.1 u.2 (pt 1))) = p1Mob c (pt 1)

/-- **The parameters `(a, κ)` near a chart point** at which the two marked point conditions hold
for `(a₀, κ₁)`, with their uniqueness near `(a₀, κ₁)` (the construction of `p1tst_exists_aOf`
at a point that is not assumed to lie in the image of the overlap). -/
theorem p1prop10_exists_aOf (hcov : P1OpenCores As) {a₀ κ₁ : ℂ} (ha₀ : a₀ ∈ t4kΛ)
    (hκ₁ : P1TripLam l κ₁) {x₀ : EX 0} (hx₀t : x₀.1 ∈ (extChartAt p1I3 p₀).target)
    (hx₀r : ‖x₀.2‖ < p1nsiRad hAs δs h0s hmonos)
    (hmk : P1prop10Mk hAs δs h0s hmonos l c p₀ x₀ (a₀, κ₁)) :
    ∃ (O : Set (EX 0)) (α : EX 0 → (ScBanach.const (ℂ × ℂ)) 0),
      IsOpen O ∧ x₀ ∈ O ∧ α x₀ = (a₀, κ₁) ∧
      (∀ x ∈ O, (α x).1 ∈ t4kΛ ∧ P1TripLam l (α x).2 ∧
        P1prop10Mk hAs δs h0s hmonos l c p₀ x (α x)) ∧
      (∀ᶠ u in 𝓝 (a₀, κ₁), ∀ x ∈ O, P1TripLam l u.2 →
        P1prop10Mk hAs δs h0s hmonos l c p₀ x u → α x = u) ∧
      IsScSmooth (E := EX) (F := ScBanach.const (ℂ × ℂ)) O α := by
  obtain ⟨S, Tset, μ, hSo, hTo, ha₀S, hSΛ, hST, hμT, hμl, hμr, hμs⟩ :=
    t4n_lam_localInv ha₀.1 ha₀.2
  have hSΛ' : S ⊆ t4kΛ := fun a ha => hSΛ a ha
  set y₀ := p1tvYs l a₀ κ₁ with hy₀
  obtain ⟨i₀, hys0, hyb0⟩ := hcov y₀.1
  obtain ⟨i₁, hys1, hyb1⟩ := hcov y₀.2
  set z₀ := ncMU (As.center i₀)
  set z₁ := ncMU (As.center i₁)
  set ψ₀ := extChartAt 𝓘(ℝ, E2) z₀
  set ψ₁ := extChartAt 𝓘(ℝ, E2) z₁
  have hsol0 : p1nsiGv hAs δs h0s hmonos i₀ (p1nsiQ i₀) 0 p₀ (x₀, ψ₀ y₀.1) = p1Mob c (pt 0) := by
    rw [p1nsiGv_chart hAs δs h0s hmonos i₀ p₀ _ hys0]; exact hmk.1
  have hsol1 : p1nsiGv hAs δs h0s hmonos i₁ (p1nsiQ i₁) 0 p₀ (x₀, ψ₁ y₀.2) = p1Mob c (pt 1) := by
    rw [p1nsiGv_chart hAs δs h0s hmonos i₁ p₀ _ hys1]; exact hmk.2
  obtain ⟨O₀, g₀, hO₀, hx₀O₀, hg₀x₀, hg₀sol, hg₀u, hg₀s⟩ :=
    p1nsi_exists_sharp1 hAs δs h0s hmonos i₀ (p1Mob c (pt 0)) p₀ hx₀t hx₀r hyb0
      (p1nsiL1_self i₀ hyb0) hsol0
  obtain ⟨O₁, g₁, hO₁, hx₀O₁, hg₁x₀, hg₁sol, hg₁u, hg₁s⟩ :=
    p1nsi_exists_sharp1 hAs δs h0s hmonos i₁ (p1Mob c (pt 1)) p₀ hx₀t hx₀r hyb1
      (p1nsiL1_self i₁ hyb1) hsol1
  set Λ' := p1tvLam z₀ z₁ l Tset
  have hΛ'o : IsOpen Λ' := isOpen_p1tvLam z₀ z₁ l hTo
  set G : EX 0 → (ScBanach.const (E2 × E2)) 0 := fun x => (g₀ x, g₁ x) with hG
  have hGc : ContinuousOn G (O₀ ∩ O₁) :=
    ((hg₀s 0).continuousOn_base.mono inter_subset_left).prodMk
      ((hg₁s 0).continuousOn_base.mono inter_subset_right)
  set O := (O₀ ∩ O₁) ∩ G ⁻¹' Λ' with hOdef
  have hO : IsOpen O := hGc.isOpen_inter_preimage (hO₀.inter hO₁) hΛ'o
  set α : EX 0 → (ScBanach.const (ℂ × ℂ)) 0 := fun x => p1tvAK μ l (p1tvCh z₀ z₁ (G x))
    with hαdef
  have hGx₀ : G x₀ = (ψ₀ y₀.1, ψ₁ y₀.2) := Prod.ext hg₀x₀ hg₁x₀
  have hCh₀ : p1tvCh z₀ z₁ (G x₀) = y₀ := by
    rw [hGx₀]
    exact Prod.ext (ψ₀.left_inv hys0) (ψ₁.left_inv hys1)
  have hgood₀ : y₀ ∈ p1tvGood l Tset := p1tvYs_good ha₀ hκ₁ (hST ha₀S)
  have hx₀O : x₀ ∈ O := by
    refine ⟨⟨hx₀O₀, hx₀O₁⟩, ?_, ?_, ?_⟩
    · change (G x₀).1 ∈ ψ₀.target
      rw [hGx₀]; exact ψ₀.map_source hys0
    · change (G x₀).2 ∈ ψ₁.target
      rw [hGx₀]; exact ψ₁.map_source hys1
    · change p1tvCh z₀ z₁ (G x₀) ∈ _
      rw [hCh₀]; exact hgood₀
  have hαx₀ : α x₀ = (a₀, κ₁) := by
    change p1tvAK μ l (p1tvCh z₀ z₁ (G x₀)) = _
    rw [hCh₀]
    exact p1tvAK_Ys ha₀ hκ₁ (hμl a₀ ha₀S)
  have hsolα : ∀ x ∈ O, (α x).1 ∈ t4kΛ ∧ P1TripLam l (α x).2 ∧
      P1prop10Mk hAs δs h0s hmonos l c p₀ x (α x) := by
    intro x hx
    obtain ⟨⟨hx0, hx1⟩, ht0, ht1, hgood⟩ := hx
    obtain ⟨haS, hK, -⟩ := p1tvAK_spec hSΛ' hμT hμr hgood
    obtain ⟨e0, e1⟩ := p1tvAK_thi hSΛ' hμT hμr hgood
    refine ⟨hSΛ' haS, hK, ?_, ?_⟩
    · change p1Mob (p1nsiCf p₀ x.1) (p1SmEx (p1H0Sec hAs δs h0s hmonos x.2.1)
        (p1tsThi l (p1tvAK μ l (p1tvCh z₀ z₁ (G x))).1
          (p1tvAK μ l (p1tvCh z₀ z₁ (G x))).2 (pt 0))) = _
      rw [e0]
      have ht0 : g₀ x ∈ ψ₀.target := ht0
      have hgv := (hg₀sol x hx0).2
      have hsrc : ψ₀.symm (g₀ x) ∈ ψ₀.source := ψ₀.map_target ht0
      rw [← ψ₀.right_inv ht0, p1nsiGv_chart hAs δs h0s hmonos i₀ p₀ x hsrc] at hgv
      exact hgv
    · change p1Mob (p1nsiCf p₀ x.1) (p1SmEx (p1H0Sec hAs δs h0s hmonos x.2.1)
        (p1tsThi l (p1tvAK μ l (p1tvCh z₀ z₁ (G x))).1
          (p1tvAK μ l (p1tvCh z₀ z₁ (G x))).2 (pt 1))) = _
      rw [e1]
      have ht1 : g₁ x ∈ ψ₁.target := ht1
      have hgv := (hg₁sol x hx1).2
      have hsrc : ψ₁.symm (g₁ x) ∈ ψ₁.source := ψ₁.map_target ht1
      rw [← ψ₁.right_inv ht1, p1nsiGv_chart hAs δs h0s hmonos i₁ p₀ x hsrc] at hgv
      exact hgv
  -- uniqueness near `(a₀, κ₁)`
  have hu₀ : ((a₀, κ₁) : ℂ × ℂ) ∈ p1tvΛ l := ⟨ha₀, hκ₁⟩
  have hc0 := p1prop10_continuousAt_thi l hu₀ (pt 0)
  have hc1 := p1prop10_continuousAt_thi l hu₀ (pt 1)
  have hev0 : ∀ᶠ u in 𝓝 ((a₀, κ₁) : ℂ × ℂ), p1tsThi l u.1 u.2 (pt 0) ∈ ψ₀.source :=
    hc0.eventually ((isOpen_extChartAt_source _).mem_nhds hys0)
  have hev1 : ∀ᶠ u in 𝓝 ((a₀, κ₁) : ℂ × ℂ), p1tsThi l u.1 u.2 (pt 1) ∈ ψ₁.source :=
    hc1.eventually ((isOpen_extChartAt_source _).mem_nhds hys1)
  have hev0' : ∀ᶠ u in 𝓝 ((a₀, κ₁) : ℂ × ℂ),
      ψ₀ (p1tsThi l u.1 u.2 (pt 0)) ∈ p1nsiL1 (A := As) i₀ (ψ₀ y₀.1) :=
    ((continuousAt_extChartAt' hys0).comp_of_eq hc0 rfl).eventually
      (isOpen_ball.mem_nhds (p1nsiL1_self i₀ hyb0))
  have hev1' : ∀ᶠ u in 𝓝 ((a₀, κ₁) : ℂ × ℂ),
      ψ₁ (p1tsThi l u.1 u.2 (pt 1)) ∈ p1nsiL1 (A := As) i₁ (ψ₁ y₀.2) :=
    ((continuousAt_extChartAt' hys1).comp_of_eq hc1 rfl).eventually
      (isOpen_ball.mem_nhds (p1nsiL1_self i₁ hyb1))
  have hevS : ∀ᶠ u in 𝓝 ((a₀, κ₁) : ℂ × ℂ), u.1 ∈ S :=
    continuous_fst.continuousAt.eventually (hSo.mem_nhds ha₀S)
  have huniq : ∀ᶠ u in 𝓝 ((a₀, κ₁) : ℂ × ℂ), ∀ x ∈ O, P1TripLam l u.2 →
      P1prop10Mk hAs δs h0s hmonos l c p₀ x u → α x = u := by
    filter_upwards [hev0, hev1, hev0', hev1', hevS] with u h0 h1 h0' h1' hS x hx hl hm
    have e0 : g₀ x = ψ₀ (p1tsThi l u.1 u.2 (pt 0)) := by
      refine (hg₀u x hx.1.1 _ h0' ?_).symm
      rw [p1nsiGv_chart hAs δs h0s hmonos i₀ p₀ _ h0]; exact hm.1
    have e1 : g₁ x = ψ₁ (p1tsThi l u.1 u.2 (pt 1)) := by
      refine (hg₁u x hx.1.2 _ h1' ?_).symm
      rw [p1nsiGv_chart hAs δs h0s hmonos i₁ p₀ _ h1]; exact hm.2
    have hCh : p1tvCh z₀ z₁ (G x) = p1tvYs l u.1 u.2 := by
      change p1tvCh z₀ z₁ (g₀ x, g₁ x) = _
      rw [e0, e1]
      exact Prod.ext (ψ₀.left_inv h0) (ψ₁.left_inv h1)
    change p1tvAK μ l (p1tvCh z₀ z₁ (G x)) = u
    rw [hCh]
    exact p1tvAK_Ys (hSΛ' hS) hl (hμl u.1 hS)
  -- sc-smoothness
  have hOd : IsScDomain EX O := p1nfi_isScDomain hO
  have hAE := isScSmooth_of_contDiffOn_const_finiteDim (F := ScBanach.const (ℂ × ℂ))
    (p1nfi_isScDomain hΛ'o) (contDiffOn_p1tvAE (μ := μ) (l := l) z₀ z₁ hTo hμs)
  have hg₀' : IsScSmooth (F := ScBanach.const E2) O g₀ :=
    IsScSmooth.of_subset hOd (fun x hx => hx.1.1) hg₀s
  have hg₁' : IsScSmooth (F := ScBanach.const E2) O g₁ :=
    IsScSmooth.of_subset hOd (fun x hx => hx.1.2) hg₁s
  have hpair := hg₀'.scPair hOd hg₁'
  have hGs : IsScSmooth (E := EX) (F := ScBanach.const (E2 × E2)) O
      (p1tvPairOp 0 ∘ scPair g₀ g₁) :=
    IsScSmooth.comp hOd (isScDomain_univ _)
      (p1tvPairOp.isScSmooth (isScDomain_univ _)) hpair
      (mapsTo_univ _ _)
  have hGs' : IsScSmooth (E := EX) (F := ScBanach.const (E2 × E2)) O G :=
    hGs.congr hOd fun _ _ => rfl
  have hsm : IsScSmooth (E := EX) (F := ScBanach.const (ℂ × ℂ)) O α :=
    IsScSmooth.comp hOd (p1nfi_isScDomain hΛ'o) hAE hGs' fun x hx => hx.2
  exact ⟨O, α, hO, hx₀O, hαx₀, hsolα, huniq, hsm⟩

end AOf

/-! ## Bubbling at `T_j` near a parameter -/

section Family

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC)

/-- **Bubbling at `T_j`, uniformly near a parameter `κ_*`**: near every point `o` of the smooth
chart, no object is isomorphic to an object of `T_j` with `|a| < η` and `|κ - κ_*| < η`. -/
theorem p1prop10_T_near_zero (j : Fin nT) (o : (p1g2Psi D .sm).O) {κs : ℂ}
    (hs : P1TripLam (D.lT j) κs) :
    ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧ o ∈ U ∧ ∃ η > 0, ∀ p ∈ U,
      ∀ q : (p1g2Psi D (.T j)).O, ‖p1propTa D j q‖ < η → ‖D.κT j + p1propTl D j q - κs‖ < η →
        IsEmpty (StableMap.Iso ((p1g2Psi D .sm).obj p).1 ((p1g2Psi D (.T j)).obj q).1) := by
  set c := D.cT j
  have hg0 : 0 < dist (p1Pt c 0) (p1Pt c 1) :=
    dist_pos.2 fun e => absurd (p1Pt_injective c e) (by decide)
  obtain ⟨ρ, hρ, δ', hδ', hequi⟩ := p1prop_sm_equi D.hAs D.δs D.h0s D.hmonos o.1 o.2.down.1 hg0
  obtain ⟨η, hη, hW⟩ := p1prop_mobInv_T hs hδ'
  refine ⟨{p | dist p.1 o.1 < ρ ∧ ‖p.2.down.1 - o.2.down.1‖ < ρ}, ?_, ?_, η, hη, ?_⟩
  · exact (isOpen_lt (continuous_fst.dist continuous_const) continuous_const).inter
      (isOpen_lt ((p1prop_continuous_xi D).sub continuous_const).norm continuous_const)
  · refine ⟨?_, ?_⟩
    · rw [dist_self]; exact hρ
    · rw [sub_self, norm_zero]; exact hρ
  intro p ⟨hp1, hp2⟩ q' hqa hql
  refine ⟨fun f => ?_⟩
  by_cases ha0 : p1propTa D j q' = 0
  · exact (p1tst_isEmpty_zero (p1tstK_lam (hΛ := D.hΛT j) (C := D.CT) (hle := D.hle)
      (hβ := isCutoff_stdCutoff) (hR := D.hRT j) (hS := D.hST j) (hE := D.hE)
      (h1 := D.hT1) (hΛo := D.hΛo j) (hκ := D.hκT j) (hρ := D.hρT j)
      (hT := subset_iUnion (p1g2Ob D) (.T j)) (haut := p1g2_haut D) q') (D.hRT j)
      (p1tstX q') ha0 (p1nst_sm_nodes (hAs := D.hAs) p.1 p.2.down.1
        (p1SmB_lt D.hAs D.δs D.h0s D.hmonos D.rSm_le p.2.down) _)).false f.symm
  obtain ⟨e0, e1⟩ := p1prop_T_iso_sig D j p q' f ha0
  have hd := hW (p1propTa D j q') (D.κT j + p1propTl D j q') ha0 (p1to_half (p1tstX q'))
    (p1tstK_lam (hΛ := D.hΛT j) (C := D.CT) (hle := D.hle)
      (hβ := isCutoff_stdCutoff) (hR := D.hRT j) (hS := D.hST j) (hE := D.hE)
      (h1 := D.hT1) (hΛo := D.hΛo j) (hκ := D.hκT j) (hρ := D.hρT j)
      (hT := subset_iUnion (p1g2Ob D) (.T j)) (haut := p1g2_haut D) q') hqa hql
  have h := hequi p.1 p.2.down.1 hp1 hp2 _ _ hd
  exact lt_irrefl _ (lt_of_eq_of_lt (congrArg₂ dist e0.symm e1.symm) h)

end Family

/-! ## The limit of the image of the overlap at `T` -/

section LimT

variable {C : NTChart sphTree2 ntCentre2} {hle : P1NBLe C} {hβ : IsCutoff stdCutoff}
  {l : ℂ} {Λ₀ : Set ℂ} {hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}} {κ₀ : ℂ} {c : p1Conf3} {r ρ : ℝ}
  {hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r}
  {hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r}
  {hE : P1TripObjE0 C} {h1 : ∀ j, (ntA2 C).s0 j = 1} {hΛo : IsOpen Λ₀} {hκ : κ₀ ∈ Λ₀}
  {hρ : 0 < ρ}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hT : p1t1Ob C hle hβ hΛ κ₀ ρ hR ⊆ ⋃ i, Ob i}
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (C.δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦT" => p1tstT C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- **At a point of the overlap the target map at `x(τ q)` (chart at any `p₀`) is the glued map
of `q`.** -/
theorem p1prop10_tg_eq {q : (ΦT).O} (hq : q ∈ p1nstV (ΦT) (Φs)) (p₀ : p1Conf3)
    (hp : (p1nstTau (ΦT) (Φs) q).1 ∈ (extChartAt p1I3 p₀).source) (y : S2) :
    p1tvTg l c p₀ (p1tstX q).1.1 (p1tstK q) (p1nstX hr' hrR' h₂ p₀ (p1nstTau (ΦT) (Φs) q)).1
        (p1H0Sec hAs δs h0s hmonos (p1nstX hr' hrR' h₂ p₀ (p1nstTau (ΦT) (Φs) q)).2.1) y =
      p1tstGl q y := by
  set z₀ := p1nstTau (ΦT) (Φs) q
  have ha0 := p1tst_V_ne_zero hr' hrR' h₂ hq
  have hgl := (p1tst_tau_iff_gl hr' hrR' h₂ q ha0 z₀).1 ⟨hq, rfl⟩
  have hcf : p1nsiCf p₀ (extChartAt p1I3 p₀ z₀.1) = z₀.1 := (extChartAt p1I3 p₀).left_inv hp
  have e1 := p1tvTg_Th l c p₀ (p1tstX q).1.1 (p1tstK q) (extChartAt p1I3 p₀ z₀.1)
    (p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos z₀).1)
    (p1tsThi l (p1tstX q).1.1 (p1tstK q) y)
  rw [p1tsTh_p1tsThi, hcf] at e1
  have e2 := hgl (p1tsThi l (p1tstX q).1.1 (p1tstK q) y)
  rw [p1tst_theta_eq ha0 (p1to_half _) (p1tstK_lam q), p1tsTh_p1tsThi] at e2
  exact e1.trans e2.symm

set_option maxHeartbeats 20000000 in
/-- **Limits of the image of the overlap at `T`**: if `p_n ∈ V`, `τ(p_n) → z₀`, `a_n → a₀ ≠ 0`
with `|a₀|` below the bounds of the cut set, `κ_n → κ₁ ∈ Λ₀` and `‖η_n‖ ≤ r'' < r`, then
`z₀ = τ(q)` for a point `q` of the overlap (the construction of `p1tfi_amb` at `z₀`). -/
theorem p1prop10_mem_of_lim (hEc : P1TripEc C) (hrad : r' ≤ p1nsiRad hAs δs h0s hmonos)
    (hcov : P1OpenCores As)
    {z₀ : (Φs).O} {ps : ℕ → (ΦT).O} (hpV : ∀ n, ps n ∈ p1nstV (ΦT) (Φs))
    (hτ : Tendsto (fun n => p1nstTau (ΦT) (Φs) (ps n)) atTop (𝓝 z₀))
    {a₀ κ₁ : ℂ} (ha : Tendsto (fun n => (p1tstX (ps n)).1.1) atTop (𝓝 a₀)) (ha₀ : a₀ ≠ 0)
    (hk : Tendsto (fun n => p1tstK (ps n)) atTop (𝓝 κ₁)) (hκ₁ : κ₁ ∈ Λ₀)
    (haA : ‖a₀‖ < saA1 (p1nb_glueCharts C)) (haS : ‖a₀‖ < ntSpA1 C) (haρ : ‖a₀‖ < ρ)
    {r'' : ℝ} (hr'' : r'' < r) (hpr : ∀ n, ‖(ps n).down.1.2‖ ≤ r'') :
    ∃ q ∈ p1nstV (ΦT) (Φs), p1nstTau (ΦT) (Φs) q = z₀ := by
  set τ := p1nstTau (ΦT) (Φs) with hτdef
  set p₀ := z₀.1 with hp₀
  set x₀ := p1nstX hr' hrR' h₂ p₀ z₀ with hx₀
  set zs := fun n => τ (ps n) with hzs
  set xs := fun n => p1nstX hr' hrR' h₂ p₀ (zs n) with hxs
  have ha₀Λ : a₀ ∈ t4kΛ := ⟨ha₀, saA1_half (p1nb_glueCharts C) haA⟩
  have hκ₁L : P1TripLam l κ₁ := hΛ hκ₁
  have haΛ : ∀ n, (p1tstX (ps n)).1.1 ∈ t4kΛ := fun n => (p1tst_sharp hr' hrR' h₂ (hpV n)).1
  have hmem : ∀ n, _ := fun n => (mem_p1NO _ _ _ _ _ _ _ _ hβ).1 (p1tstX (ps n)).2
  have hsrc : ∀ᶠ n in atTop, (zs n).1 ∈ (chartAt (ModelProd E2 (ModelProd E2 E2)) p₀).source :=
    ((continuous_fst.tendsto z₀).comp hτ).eventually
      ((chartAt (ModelProd E2 (ModelProd E2 E2)) p₀).open_source.mem_nhds (mem_chart_source _ _))
  have hxt : Tendsto xs atTop (𝓝 x₀) :=
    (p1prop8_continuousAt_X hr' hrR' h₂ p₀ (mem_chart_source _ p₀)).tendsto.comp hτ
  have hak : Tendsto (fun n => (((p1tstX (ps n)).1.1, p1tstK (ps n)) : ℂ × ℂ)) atTop
      (𝓝 (a₀, κ₁)) := ha.prodMk_nhds hk
  have hcf₀ : p1nsiCf p₀ x₀.1 = z₀.1 :=
    (extChartAt p1I3 p₀).left_inv (mem_extChartAt_source p₀)
  -- the two marked point conditions at `z₀`
  have hmkj : ∀ j : Fin 3, j = 0 ∨ j = 1 → p1Mob z₀.1 (p1SmEx (p1H0Sec hAs δs h0s hmonos x₀.2.1)
      (p1tsThi l a₀ κ₁ (pt j))) = p1Mob c (pt j) := by
    intro j hj
    have T1 : Tendsto (fun n => (zs n).1) atTop (𝓝 z₀.1) := (continuous_fst.tendsto _).comp hτ
    have T2 : Tendsto (fun n => (xs n).2.1) atTop (𝓝 x₀.2.1) :=
      ((continuous_subtype_val.comp continuous_snd).tendsto _).comp hxt
    have hu : ((a₀, κ₁) : ℂ × ℂ) ∈ p1tvΛ l := ⟨ha₀Λ, hκ₁L⟩
    have T3' := (p1prop10_continuousAt_thi l hu (pt j)).tendsto.comp hak
    have T3 : Tendsto (fun n => p1tsThi l (p1tstX (ps n)).1.1 (p1tstK (ps n)) (pt j)) atTop
        (𝓝 (p1tsThi l a₀ κ₁ (pt j))) := T3'
    have T4 : Tendsto (fun n => p1SmEx (p1H0Sec hAs δs h0s hmonos (xs n).2.1)
        (p1tsThi l (p1tstX (ps n)).1.1 (p1tstK (ps n)) (pt j))) atTop
        (𝓝 (p1SmEx (p1H0Sec hAs δs h0s hmonos x₀.2.1) (p1tsThi l a₀ κ₁ (pt j)))) :=
      ((p1nfi_continuous_ex hAs δs h0s hmonos).tendsto _).comp (T2.prodMk_nhds T3)
    have T5 : Tendsto (fun n => p1Mob (zs n).1 (p1SmEx (p1H0Sec hAs δs h0s hmonos (xs n).2.1)
        (p1tsThi l (p1tstX (ps n)).1.1 (p1tstK (ps n)) (pt j)))) atTop
        (𝓝 (p1Mob z₀.1 (p1SmEx (p1H0Sec hAs δs h0s hmonos x₀.2.1)
          (p1tsThi l a₀ κ₁ (pt j))))) :=
      ((contMDiff_p1Mob.continuous.tendsto _).comp (T1.prodMk_nhds T4) :)
    refine tendsto_nhds_unique T5 (tendsto_const_nhds.congr fun n => ?_)
    rcases hj with rfl | rfl
    · exact ((p1tst_sharp hr' hrR' h₂ (hpV n)).2.1).symm
    · exact ((p1tst_sharp hr' hrR' h₂ (hpV n)).2.2).symm
  have hmk : P1prop10Mk hAs δs h0s hmonos l c p₀ x₀ (a₀, κ₁) := by
    refine ⟨?_, ?_⟩
    · rw [hcf₀]; exact hmkj 0 (Or.inl rfl)
    · rw [hcf₀]; exact hmkj 1 (Or.inr rfl)
  have hx₀t : x₀.1 ∈ (extChartAt p1I3 p₀).target := mem_extChartAt_target p₀
  have hx₀r : ‖x₀.2‖ < p1nsiRad hAs δs h0s hmonos := (p1ss_xi_lt z₀).trans_le hrad
  obtain ⟨O, α, hO, hx₀O, hαx₀, hsolα, huniq, hsm⟩ :=
    p1prop10_exists_aOf hAs δs h0s hmonos l c p₀ hcov ha₀Λ hκ₁L hx₀t hx₀r hmk
  have hαn : ∀ᶠ n in atTop, xs n ∈ O ∧
      α (xs n) = ((p1tstX (ps n)).1.1, p1tstK (ps n)) ∧
      (zs n).1 ∈ (extChartAt p1I3 p₀).source := by
    filter_upwards [hxt.eventually (hO.mem_nhds hx₀O), hak.eventually huniq, hsrc]
      with n hxn hun hsn
    have hsn' : (zs n).1 ∈ (extChartAt p1I3 p₀).source := by rw [extChartAt_source]; exact hsn
    have hcf : p1nsiCf p₀ (xs n).1 = (zs n).1 := (extChartAt p1I3 p₀).left_inv hsn'
    refine ⟨hxn, hun _ hxn (p1tstK_lam _) ⟨?_, ?_⟩, hsn'⟩
    · change p1Mob (p1nsiCf p₀ (xs n).1) _ = _
      rw [hcf]; exact (p1tst_sharp hr' hrR' h₂ (hpV n)).2.1
    · change p1Mob (p1nsiCf p₀ (xs n).1) _ = _
      rw [hcf]; exact (p1tst_sharp hr' hrR' h₂ (hpV n)).2.2
  have hTGn : ∀ᶠ n in atTop, ∀ y, p1tvTg l c p₀ (α (xs n)).1 (α (xs n)).2 (xs n).1
      (p1H0Sec hAs δs h0s hmonos (xs n).2.1) y = p1tstGl (ps n) y := by
    filter_upwards [hαn] with n hn y
    rw [hn.2.1]
    exact p1prop10_tg_eq hr' hrR' h₂ (hpV n) p₀ hn.2.2 y
  -- `α` near `x₀` and the margin
  have hαc : ContinuousOn α O := (hsm 0).continuousOn_base
  have hαat : ContinuousAt α x₀ := hαc.continuousAt (hO.mem_nhds hx₀O)
  have hαΛ : ∀ᶠ x in 𝓝 x₀, α x ∈ p1tvΛ l :=
    Filter.mem_of_superset (hO.mem_nhds hx₀O) fun x hx => ⟨(hsolα x hx).1, (hsolα x hx).2.1⟩
  have hw₀ : x₀.1 ∈ (extChartAt p1I3 p₀).target := mem_extChartAt_target p₀
  have hpos : ∀ y, 0 < p1tfiMg hAs δs h0s hmonos l c p₀ α x₀ y := by
    intro y
    obtain ⟨m, hm, hmb⟩ := p1prop8_margin_lb (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
      isCutoff_stdCutoff hR y
    have hlim := (p1tfi_continuousAt_mg hAs δs h0s hmonos l c p₀ hαat hαΛ hw₀ y).tendsto.comp
        (hxt.prodMk_nhds (tendsto_const_nhds (x := y)))
    have hge : ∀ᶠ n in atTop, m ≤ ((fun p : ((ScBanach.const (E2 × E2 × E2)).prod
        (p1H0 hAs δs h0s hmonos)) 0 × S2 => p1tfiMg hAs δs h0s hmonos l c p₀ α p.1 p.2) ∘
          fun n => (xs n, y)) n := by
      filter_upwards [hTGn] with n hn
      change m ≤ p1tfiMg hAs δs h0s hmonos l c p₀ α (xs n) y
      unfold p1tfiMg
      rw [hn y]
      exact hmb _ (hmem n).2.2 _ (haΛ n)
    exact hm.trans_le (ge_of_tendsto hlim hge)
  obtain ⟨m, hm, N, hNo, hx₀N, hNm⟩ :=
    p1tfi_margin hAs δs h0s hmonos l c p₀ hαat hαΛ hw₀ hpos
  -- the two families and the gluing data
  obtain ⟨B, hBo, ha₀B, hBp, Γ, hΓf, hΓr⟩ := p1nse_exists_neckFam (p1nb_isStdNeck C) h1
    (p1nb_glueCharts C) C.δ C.h0 C.hmono C.hδ0 (Bs := p1nsCst E2 As) δs h0s hmonos
    (contMDiff_p1nsCut _ _) p1nfi_th0 p1nfi_th1 ha₀Λ haA
  have hΓ : P1nfiNeckRep (p1nb_isStdNeck C) C.δ C.h0 C.hmono As B Γ := hΓr
  obtain ⟨Bu, hBuo, ha₀Bu, -, U, hUf, hUr⟩ := p1tse_exists_xiFam As δs h0s hmonos l ha₀Λ hκ₁L
  have hUr' : P1tfiXiRep δs h0s hmonos l U Bu := hUr
  obtain ⟨GB⟩ := exists_glueData sphere3_chartsOnto (p1nsCst E3 As) rfl
  -- the bump
  let u₀ : (ℂ × ℂ) × (E2 × E2 × E2) := ((a₀, κ₁), x₀.1)
  have hu₀L : u₀ ∈ p1tvLamU l p₀ := ⟨⟨ha₀Λ, hκ₁L⟩, hw₀⟩
  obtain ⟨ε, hε, hεL⟩ := Metric.isOpen_iff.1 (isOpen_p1tvLamU l p₀) u₀ hu₀L
  let φb : ContDiffBump u₀ := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  have hρb : ContDiff ℝ ∞ (φb : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ) := φb.contDiff
  have hρs : tsupport (φb : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ) ⊆ p1tvLamU l p₀ := by
    rw [φb.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change ε / 2 < ε; linarith)).trans hεL
  -- the open set `O₁`
  let W : Set ((ℂ × ℂ) × (E2 × E2 × E2)) :=
    {u | u.1.1 ∈ B ∧ u.1 ∈ Bu ∧ ‖u.1.1‖ < ntSpA1 C ∧ ‖u.1.1‖ < ρ ∧ u.1.2 ∈ Λ₀} ∩
      Metric.ball u₀ (ε / 4)
  have hWo : IsOpen W := by
    refine IsOpen.inter ?_ Metric.isOpen_ball
    have c11 : Continuous fun u : (ℂ × ℂ) × (E2 × E2 × E2) => u.1.1 :=
      continuous_fst.comp continuous_fst
    have c12 : Continuous fun u : (ℂ × ℂ) × (E2 × E2 × E2) => u.1.2 :=
      continuous_snd.comp continuous_fst
    exact (hBo.preimage c11).inter ((hBuo.preimage continuous_fst).inter
      ((isOpen_lt c11.norm continuous_const).inter ((isOpen_lt c11.norm continuous_const).inter
        (hΛo.preimage c12))))
  let O₁ : Set (((ScBanach.const (E2 × E2 × E2)).prod (p1H0 hAs δs h0s hmonos)) 0) :=
    (O ∩ (fun x => ((α x, x.1) : (ℂ × ℂ) × (E2 × E2 × E2))) ⁻¹' W) ∩ N
  have hpc : ContinuousOn (fun x : ((ScBanach.const (E2 × E2 × E2)).prod
      (p1H0 hAs δs h0s hmonos)) 0 => ((α x, x.1) : (ℂ × ℂ) × (E2 × E2 × E2))) O :=
    hαc.prodMk continuous_fst.continuousOn
  have hO₁o : IsOpen O₁ := (hpc.isOpen_inter_preimage hO hWo).inter hNo
  have hO₁O : O₁ ⊆ O := fun x hx => hx.1.1
  have hαB : MapsTo (fun x => (α x).1) O₁ B := fun x hx => hx.1.2.1.1
  have hαBu : MapsTo α O₁ Bu := fun x hx => hx.1.2.1.2.1
  have hρ1 : ∀ x ∈ O₁, (φb : (ℂ × ℂ) × (E2 × E2 × E2) → ℝ) (α x, x.1) = 1 := fun x hx =>
    φb.one_of_mem_closedBall (Metric.ball_subset_closedBall hx.1.2.2)
  have hαsm : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) O₁ α :=
    hsm.of_subset (p1nfi_isScDomain hO₁o) hO₁O
  let gF := p1tvCoef l c p₀ As hρb hρs hm (p1tvFv l c p₀) fun _ => p1tvFv_smooth
  let gZ := p1tvCoef l c p₀ As hρb hρs hm (p1tvZv l c p₀) fun _ => p1tvZv_smooth
  let F := p1tfiFm C hEc h1 hAs δs h0s hmonos GB gF gZ U Γ κ₀ α
  have hFsm : IsScSmooth O₁ F :=
    isScSmooth_p1tfiFm C hEc h1 hAs δs h0s hmonos GB gF gZ U Γ κ₀ hO₁o hαsm hBuo hαBu
      (fun n => (hUf n).mono subset_rfl) hBo hαB hΓ hΓf
  have hpt : ∀ x ∈ O₁, _ := fun x hx =>
    p1tfi_pt C hEc h1 hAs δs h0s hmonos GB l c p₀ hρb hρs hm U Γ hΓ hUr' rfl
      ⟨(hsolα x (hO₁O hx)).1, (hsolα x (hO₁O hx)).2.1⟩ (hαB hx) (hαBu hx) (hρ1 x hx)
      (hNm x hx.2) (hsolα x (hO₁O hx)).2.2.1 (hsolα x (hO₁O hx)).2.2.2
  have hproj : ∀ x ∈ O₁, ∀ hv : p1neVec (p1nb_isStdNeck C) C.δ C.h0 C.hmono As δs h0s hmonos
        (p1nsSB GB δs h0s hmonos gF 0 (p1tfiXm hAs δs h0s hmonos U α x))
        (Γ (α x).1 0 (p1nsSB GB δs h0s hmonos gZ 0 (p1tfiXm hAs δs h0s hmonos U α x))) ∈
        p1NEu (p1nb_isStdNeck C) C.δ C.h0 C.hmono,
      p1NProj (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C)
        (p1nb_sigDisc C) hβ (α x).1 (p1neEu (p1nb_dense C) hv) = p1neEu (p1nb_dense C) hv := by
    intro x hx hv
    obtain ⟨-, -, hNk, -, -, -⟩ := hpt x hx
    exact p1ne_proj (hD := p1nb_dense C) (p1nb_glueCharts C) (p1nb_sigDisc C)
      (hBp _ (hαB hx)).1.1 (hBp _ (hαB hx)).2 hNk hv
  have hx₀O₁ : x₀ ∈ O₁ := by
    refine ⟨⟨hx₀O, ?_, ?_⟩, hx₀N⟩
    · change (α x₀).1 ∈ B ∧ α x₀ ∈ Bu ∧ ‖(α x₀).1‖ < ntSpA1 C ∧ ‖(α x₀).1‖ < ρ ∧
        (α x₀).2 ∈ Λ₀
      rw [hαx₀]
      exact ⟨ha₀B, ha₀Bu, haS, haρ, hκ₁⟩
    · change dist ((α x₀, x₀.1) : (ℂ × ℂ) × (E2 × E2 × E2)) u₀ < ε / 4
      rw [hαx₀, dist_self]; positivity
  -- `F(x_n) = η_n` along the sequence
  have hvn : ∀ᶠ n in atTop, (F (xs n)).2.1 = (ps n).down.1.2.1 := by
    filter_upwards [hxt.eventually (hO₁o.mem_nhds hx₀O₁), hαn, hTGn] with n hxn hn hTn
    obtain ⟨hv, hvx, hNk, hvF, hT, himg⟩ := hpt (xs n) hxn
    have hπ := hproj (xs n) hxn hv
    have hgl := fun y =>
      p1ne_gl_vec (hD := p1nb_dense C) h1 (hBp _ (hαB hxn)).1 hT himg hvF hNk hv y
    have ha : (α (xs n)).1 = (p1tstX (ps n)).1.1 := by rw [hn.2.1]
    change (p1tfiV C hEc h1 hAs δs h0s hmonos GB gF gZ U Γ α (xs n)).1 = _
    rw [hvx]
    change (p1neEu (p1nb_dense C) hv).1 = _
    generalize p1neEu (p1nb_dense C) hv = V at hπ hgl ⊢
    rw [ha] at hπ
    have hgl' : ∀ y, p1NGl stdCutoff (p1tstX (ps n)).1.1 (p1NPre p1NLoc (p1NEta
        (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) V)) y = p1tstGl (ps n) y := by
      intro y
      have e := hgl y
      rw [hTn y] at e
      beta_reduce at e
      rw [ha] at e
      exact e
    have e := p1nfi_eu_eq (hσ := p1nb_sigDisc C) (hβ := isCutoff_stdCutoff) h1 (haΛ n).1
      (hmem n).1 hπ (hmem n).2.1 hgl'
    have e2 : (p1tstX (ps n)).1.2.1 = (ps n).down.1.2.1 := by
      rw [show (p1tstX (ps n)).1.2 = p1nbIncl C hle (p1tuPt (p1t1In (ps n).down)).1.2 from rfl,
        p1nbIncl_val]
      rfl
    exact (congrArg Subtype.val e).trans e2
  have hFc : ContinuousAt F x₀ := (hFsm 0).continuousOn_base.continuousAt (hO₁o.mem_nhds hx₀O₁)
  have hFr : ‖(F x₀).2‖ ≤ r'' := by
    have hl : Tendsto (fun n => ‖(F (xs n)).2‖) atTop (𝓝 ‖(F x₀).2‖) :=
      (continuous_norm.tendsto _).comp ((continuous_snd.tendsto _).comp (hFc.tendsto.comp hxt))
    refine le_of_tendsto hl ?_
    filter_upwards [hvn] with n hn
    change ‖(F (xs n)).2‖ ≤ r''
    rw [p1nb_norm_sub, hn, ← p1nb_norm_sub]
    exact hpr n
  -- the point of the cut set over `x₀` and the inverse property at `z₀`
  obtain ⟨hv, hvx, hNk, hvF, hTc, himg⟩ := hpt x₀ hx₀O₁
  have hEu : p1neVec (p1nb_isStdNeck C) C.δ C.h0 C.hmono As δs h0s hmonos
      (p1nsSB GB δs h0s hmonos gF 0 (p1tfiXm hAs δs h0s hmonos U α x₀))
      (Γ (α x₀).1 0 (p1nsSB GB δs h0s hmonos gZ 0 (p1tfiXm hAs δs h0s hmonos U α x₀))) ∈
      ntEu C := hvx ▸ (p1tfiV C hEc h1 hAs δs h0s hmonos GB gF gZ U Γ α x₀).2
  have hy : (((α x₀).1, p1neEu (p1nb_dense C) hv) :
      ((ScBanach.const ℂ).prod (p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C))) 0)
      ∈ p1NO (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C)
        (p1nb_sigDisc C) C.hδ0 hβ r := by
    refine (mem_p1NO _ _ _ _ _ _ _ _ hβ).2 ⟨(hBp _ (hαB hx₀O₁)).2, hproj x₀ hx₀O₁ hv, ?_⟩
    have h2 : ‖(F x₀).2‖ < r := hFr.trans_lt hr''
    rw [p1nb_norm_sub] at h2
    change ‖(p1tfiV C hEc h1 hAs δs h0s hmonos GB gF gZ U Γ α x₀).1‖ < r at h2
    rw [hvx] at h2
    rw [p1nb_norm_sub]
    exact h2
  have hW' := hx₀O₁.1.2.1
  have hz' := p1tv_mem_O C hβ (κ₀ := κ₀) hW'.2.2.2.2 hy hW'.2.2.1 hW'.2.2.2.1 hEu
  have hTz : ∀ y, p1tvTg l c p₀ (α x₀).1 (α x₀).2 x₀.1 (p1H0Sec hAs δs h0s hmonos x₀.2.1)
      (p1tsTh l (α x₀).1 (α x₀).2 y) = p1MobInv c (p1Mob z₀.1 (p1SmEx (p1H0Sec hAs δs h0s hmonos
        (p1ssXi hAs δs h0s hmonos z₀).1) y)) := fun y => by
    rw [p1tvTg_Th, hcf₀]
    rfl
  have hV := p1tv_mem_V hr' hrR' h₂ (hΛ := hΛ) (hR := hR) (hS := hS) (hE := hE)
    (h1 := h1) (hΛo := hΛo) (hκ := hκ) (hρ := hρ) (hT := hT)
    (hBp _ (hαB hx₀O₁)).1 hTc himg hvF hNk hv hEu hz' z₀ hTz
  exact ⟨_, hV.1, hV.2⟩

end LimT

/-! ## The field `smAt` at `T_j` -/

section FamilyT

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (j : Fin nT)

local notation "ΦT'" => p1tstT D.CT D.hle isCutoff_stdCutoff (D.hΛT j) (D.hRT j) (D.hST j) D.hE
  D.hT1 (D.hΛo j) (D.hκT j) (D.hρT j) (subset_iUnion (p1g2Ob D) (P1GIdx.T j))
  (haut := p1g2_haut D)
local notation "Φs'" => p1ssLift (δ := D.δs) (hA := D.hAs) D.rSm_pos D.rSm_le
  (p1g2Sub D P1GIdx.sm) (haut := p1g2_haut D)

/-- The section component of a point of `T_j` is continuous. -/
lemma p1prop10_continuous_v :
    Continuous (fun x : (p1g2Psi D (.T j)).O => x.down.1.2) :=
  continuous_snd.comp (p1prop_continuous_Tv D j)

lemma p1prop10_continuous_avec :
    Continuous (fun x : (p1g2Psi D (.T j)).O => x.down.1.1.2) :=
  continuous_snd.comp (continuous_fst.comp (p1prop_continuous_Tv D j))

set_option maxHeartbeats 4000000 in
/-- **The field `smAt` of `P1G2Proper` at the chart `T_j`**, at every point `o`. -/
theorem p1prop10_smAt_T (o : (p1g2Psi D (.T j)).O) :
    ∃ U : Set (p1g2Psi D (.T j)).O, IsOpen U ∧ o ∈ U ∧
      T4gClosedAt (p1g2Psi D (.T j)) (p1g2Psi D .sm) U := by
  have : SecondCountableTopology (p1g2Psi D .sm).O := p1g2_hSC D .sm
  obtain ⟨hou, hoρ⟩ := o.down.2
  obtain ⟨hoκ, hoO, hoA⟩ := (p1tuO_mem_iff D.CT isCutoff_stdCutoff).1 hou
  obtain ⟨hoS, -, hor⟩ := (ntO_mem_iff D.CT isCutoff_stdCutoff).1 hoO
  set M := min (min (ntSpA1 D.CT) (D.ρT j)) (saA1 (p1nb_glueCharts D.CT)) with hM
  have hoM : ‖o.down.1.1.2‖ < M := lt_min (lt_min hoS hoρ) hoA
  set A'' := (‖o.down.1.1.2‖ + M) / 2 with hA''
  have hA''M : A'' < M := by rw [hA'']; linarith
  set κo := D.κT j + o.down.1.1.1 with hκo
  obtain ⟨ε, hε, hεΛ⟩ := Metric.isOpen_iff.1 (D.hΛo j) κo hoκ
  set r'' := (‖o.down.1.2‖ + D.rT j) / 2 with hr''
  have hr''lt : r'' < D.rT j := by rw [hr'']; linarith
  refine ⟨{x | ‖x.down.1.1.2‖ < A'' ∧ ‖D.κT j + x.down.1.1.1 - κo‖ < ε / 2 ∧
      ‖x.down.1.2‖ < r''},
    (isOpen_lt (p1prop10_continuous_avec D j).norm continuous_const).inter
      ((isOpen_lt ((continuous_const.add (p1prop_continuous_Tl D j)).sub continuous_const).norm
        continuous_const).inter
        (isOpen_lt (p1prop10_continuous_v D j).norm continuous_const)),
    ⟨by rw [hA'']; linarith, by rw [sub_self, norm_zero]; positivity,
      by rw [hr'']; linarith⟩, ?_⟩
  refine p1prop8_closedAt_of_seq fun q ps q' hpU hiso hq => ?_
  have : Nonempty (Φs').O := ⟨(p1Std, ULift.up ⟨0, mem_ball_self D.rSm_pos⟩)⟩
  have hV : ∀ n, ps n ∈ p1nstV (ΦT') (Φs') := fun n => ⟨q' n, hiso n⟩
  have hτ : ∀ n, q' n = p1nstTau (ΦT') (Φs') (ps n) := fun n =>
    p1tst_tau_eq D.rSm_pos D.rSm_le (p1g2Sub D .sm) (hiso n).some
  set K : Set (ℂ × ℂ) := closedBall 0 A'' ×ˢ closedBall κo (ε / 2) with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hKn : ∀ n, ((p1propTa D j (ps n), D.κT j + p1propTl D j (ps n)) : ℂ × ℂ) ∈ K :=
    fun n => ⟨mem_closedBall_zero_iff.2 ((norm_le_pi_norm (ps n).down.1.1.2 p1nbJ).trans
      (hpU n).1.le), mem_closedBall_iff_norm.2 (hpU n).2.1.le⟩
  obtain ⟨u, huK, φ, hφ, hlim⟩ := hKc.tendsto_subseq hKn
  have hκΛ : u.2 ∈ D.ΛT j :=
    hεΛ (Metric.closedBall_subset_ball (by linarith) (mem_closedBall_iff_norm.2
      (mem_closedBall_iff_norm.1 huK.2)))
  have hτ' : Tendsto (fun n => p1nstTau (ΦT') (Φs') (ps (φ n))) atTop (𝓝 q) :=
    (hq.comp hφ.tendsto_atTop).congr fun n => hτ _
  have ha0 : u.1 ≠ 0 := by
    intro e
    obtain ⟨W, hWo, hqW, η, hη, hW⟩ := p1prop10_T_near_zero D j q (D.hΛT j hκΛ)
    have h1 : ∀ᶠ n in atTop, q' (φ n) ∈ W :=
      (hq.comp hφ.tendsto_atTop).eventually (hWo.mem_nhds hqW)
    have h2 : ∀ᶠ n in atTop, ‖p1propTa D j (ps (φ n))‖ < η :=
      ((continuous_norm.tendsto _).comp ((continuous_fst.tendsto _).comp hlim)).eventually
        (gt_mem_nhds (by rw [e, norm_zero]; exact hη))
    have h3 : ∀ᶠ n in atTop, ‖D.κT j + p1propTl D j (ps (φ n)) - u.2‖ < η :=
      (((continuous_snd.tendsto _).comp hlim).sub_const u.2).norm.eventually
        (gt_mem_nhds (by rw [sub_self, norm_zero]; exact hη))
    obtain ⟨n, hn1, hn2, hn3⟩ := (h1.and (h2.and h3)).exists
    exact (hW _ hn1 _ hn2 hn3).false (hiso (φ n)).some.symm
  have huA : ‖u.1‖ < M := (mem_closedBall_zero_iff.1 huK.1).trans_lt hA''M
  have ha' : Tendsto (fun n => (p1tstX (hΛ := D.hΛT j) (hR := D.hRT j) (hS := D.hST j)
      (hE := D.hE) (h1 := D.hT1) (hΛo := D.hΛo j) (hκ := D.hκT j) (hρ := D.hρT j)
      (hT := subset_iUnion (p1g2Ob D) (P1GIdx.T j)) (haut := p1g2_haut D) (ps (φ n))).1.1)
      atTop (𝓝 u.1) := by
    have h := (continuous_fst.tendsto u).comp hlim
    exact h
  have hk' : Tendsto (fun n => p1tstK (hΛ := D.hΛT j) (hR := D.hRT j) (hS := D.hST j)
      (hE := D.hE) (h1 := D.hT1) (hΛo := D.hΛo j) (hκ := D.hκT j) (hρ := D.hρT j)
      (hT := subset_iUnion (p1g2Ob D) (P1GIdx.T j)) (haut := p1g2_haut D) (ps (φ n)))
      atTop (𝓝 u.2) := by
    have h := (continuous_snd.tendsto u).comp hlim
    exact h
  obtain ⟨p, hpV, hpτ⟩ := p1prop10_mem_of_lim (hΛ := D.hΛT j) (hR := D.hRT j) (hS := D.hST j)
    (hE := D.hE) (h1 := D.hT1) (hΛo := D.hΛo j) (hκ := D.hκT j) (hρ := D.hρT j)
    (hT := subset_iUnion (p1g2Ob D) (P1GIdx.T j)) (haut := p1g2_haut D) (hAs := D.hAs)
    D.rSm_pos D.rSm_le (p1g2Sub D .sm) D.hEc D.rSm_le_nsi D.hcov (fun n => hV _) hτ'
    ha' ha0 hk' hκΛ
    (huA.trans_le (min_le_right _ _)) (huA.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    (huA.trans_le ((min_le_left _ _).trans (min_le_right _ _))) hr''lt
    (fun n => (hpU _).2.2.le)
  obtain ⟨f⟩ := p1nstTau_iso hpV
  rw [hpτ] at f
  exact ⟨p, ⟨f⟩⟩

end FamilyT

/-! ## A covering family with `ends` and `smAt` at the charts `N` and `T` -/

/-- **A covering family with the field `ends` of `P1G2Proper` and the field `smAt` at every
chart `N_{s,j}` and `T_j`** (at every point, in particular off the overlap), for every number
`nT` of charts at `D₁₂₃`. -/
theorem p1prop10_exists_cover_smAt (nT : ℕ) :
    ∃ (nN nC : ℕ) (D : P1GData2 nN nT nC), P1G2Cover D ∧
      (∀ i, i ≠ .sm → ∀ o : (p1g2Psi D .sm).O, ∃ U : Set (p1g2Psi D .sm).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D .sm) (p1g2Psi D i) U) ∧
      (∀ s j, ∀ o : (p1g2Psi D (.N s j)).O, ∃ U : Set (p1g2Psi D (.N s j)).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D (.N s j)) (p1g2Psi D .sm) U) ∧
      (∀ j, ∀ o : (p1g2Psi D (.T j)).O, ∃ U : Set (p1g2Psi D (.T j)).O, IsOpen U ∧
        o ∈ U ∧ T4gClosedAt (p1g2Psi D (.T j)) (p1g2Psi D .sm) U) := by
  obtain ⟨nN, nC, D, hc, hmid⟩ := p1prop7_exists_cover nT
  exact ⟨nN, nC, D, hc, p1prop7_ends D hmid, fun s j o => p1prop9_smAt_N D s j hmid o,
    fun j o => p1prop10_smAt_T D j o⟩

end GWMemoir
