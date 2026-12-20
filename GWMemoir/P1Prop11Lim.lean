import GWMemoir.P1Prop11

/-!
# Theorem 3.22 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: limits of the image of the overlap at a corner chart

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22 (the chart
family is Hausdorff and proper), for the field `smAt` of `P1G2Proper` at the corner charts; the
analogue of `p1prop8_mem_of_lim` and `p1prop10_mem_of_lim` for the corner chart, with the
construction of `p1cfi_amb` (`GWMemoir.P1CSmInv19`) at a limit point.

* `p1prop11_exists_aOf`: the parameters `(a₁, a₂)` near a chart point of the smooth chart at
  which the two marked point conditions hold, with their uniqueness near `(a₁⁰, a₂⁰)`;
* `p1prop11_tg_eq`: at a point `q` of the overlap, the target map at `x(τ q)` (chart at any
  `p₀`) read through `S_{a₁}` is the glued map of `q`;
* **`p1prop11_mem_of_lim`**: if `p_n` lie in the overlap, `τ(p_n) → z₀`, `(a₁, a₂)(p_n) → a₀`
  with `a₀₁, a₀₂ ≠ 0` and `|a₀|` below the bounds of the cut set, and `‖v_n‖ ≤ r'' < r`, then
  `z₀ = τ(q)` for a point `q` of the overlap.  The margin at the limit is bounded below by
  `p1prop11_margin_lb` along the sequence; the vectors of the construction at `x(τ p_n)` are
  `v_n` (`p1ci_inj11`), so that `‖v(x(z₀))‖ ≤ r''`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- `(a₁, a₂) ↦ Θ_C(a₁, a₂)⁻¹(y)` is continuous at every point of `Λ × Λ`. -/
lemma p1prop11_continuousAt_thi (τ : Equiv.Perm (Fin 3)) {u : ℂ × ℂ} (hu₁ : u.1 ∈ t4kΛ)
    (hu₂ : u.2 ∈ t4kΛ) (y : S2) :
    ContinuousAt (fun v : ℂ × ℂ => p1csThi τ v.1 v.2 y) u := by
  have h := (contMDiffAt_p1csThif τ hu₁ hu₂ y).continuousAt.comp
    (f := fun v : ℂ × ℂ => ((v.1, v.2, y) : ℂ × ℂ × S2))
    ((continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousAt)
  refine h.congr ?_
  filter_upwards [(isOpen_t4kΛ.preimage continuous_fst).mem_nhds hu₁] with v hv
  exact (p1csThi_eq_f τ hv v.2 y).symm

section AOf

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As) (δs : ℕ → ℝ)
  (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (τ : Equiv.Perm (Fin 3)) (c p₀ : p1Conf3)

set_option quotPrecheck false in
local notation "EX" => (ScBanach.const (E2 × E2 × E2)).prod (p1H0 hAs δs h0s hmonos)

/-- The two marked point conditions at a chart point `x` for the parameters `(a₁, a₂)`. -/
def P1prop11Mk (x : EX 0) (u : ℂ × ℂ) : Prop :=
  ∀ l : Fin 2, p1Mob (p1nsiCf p₀ x.1) (p1SmEx (p1H0Sec hAs δs h0s hmonos x.2.1)
      (p1csThi τ u.1 u.2 (pt (Fin.castSucc l)))) = p1Mob c (pt (Fin.castSucc l))

/-- **The parameters `(a₁, a₂)` near a chart point** at which the two marked point conditions
hold for `a₀`, with their uniqueness near `a₀` (the construction of `p1cst_exists_aOf` at a point
that is not assumed to lie in the image of the overlap). -/
theorem p1prop11_exists_aOf (hcov : P1OpenCores As) {a₀ : ℂ × ℂ} (ha₁ : a₀.1 ∈ t4kΛ)
    (ha₂ : a₀.2 ∈ t4kΛ) {x₀ : EX 0} (hx₀t : x₀.1 ∈ (extChartAt p1I3 p₀).target)
    (hx₀r : ‖x₀.2‖ < p1nsiRad hAs δs h0s hmonos)
    (hmk : P1prop11Mk hAs δs h0s hmonos τ c p₀ x₀ a₀) :
    ∃ (O : Set (EX 0)) (α : EX 0 → (ScBanach.const (ℂ × ℂ)) 0),
      IsOpen O ∧ x₀ ∈ O ∧ α x₀ = a₀ ∧
      (∀ x ∈ O, (α x).1 ∈ t4kΛ ∧ (α x).2 ∈ t4kΛ ∧
        P1prop11Mk hAs δs h0s hmonos τ c p₀ x (α x)) ∧
      (∀ᶠ u in 𝓝 a₀, ∀ x ∈ O, P1prop11Mk hAs δs h0s hmonos τ c p₀ x u → α x = u) ∧
      IsScSmooth (E := EX) (F := ScBanach.const (ℂ × ℂ)) O α := by
  set a₁ := a₀.1
  set a₂ := a₀.2
  obtain ⟨S₁, T₁, μ₁, hSo₁, hTo₁, ha₁S, hSΛ₁, hST₁, hμT₁, hμl₁, hμr₁, hμs₁⟩ :=
    t4n_lam_localInv ha₁.1 ha₁.2
  obtain ⟨S₂, T₂, μ₂, hSo₂, hTo₂, ha₂S, hSΛ₂, hST₂, hμT₂, hμl₂, hμr₂, hμs₂⟩ :=
    t4n_lam_localInv ha₂.1 ha₂.2
  have hSΛ₁' : S₁ ⊆ t4kΛ := fun a ha => hSΛ₁ a ha
  have hSΛ₂' : S₂ ⊆ t4kΛ := fun a ha => hSΛ₂ a ha
  set y₀ := p1crYs τ a₁ a₂ with hy₀
  obtain ⟨i₀, hys0, hyb0⟩ := hcov y₀.1
  obtain ⟨i₁, hys1, hyb1⟩ := hcov y₀.2
  set z₀ := ncMU (As.center i₀)
  set z₁ := ncMU (As.center i₁)
  set ψ₀ := extChartAt 𝓘(ℝ, E2) z₀
  set ψ₁ := extChartAt 𝓘(ℝ, E2) z₁
  have hsol0 : p1nsiGv hAs δs h0s hmonos i₀ (p1nsiQ i₀) 0 p₀ (x₀, ψ₀ y₀.1) =
      p1Mob c (pt 0) := by
    rw [p1nsiGv_chart hAs δs h0s hmonos i₀ p₀ _ hys0]; exact hmk 0
  have hsol1 : p1nsiGv hAs δs h0s hmonos i₁ (p1nsiQ i₁) 0 p₀ (x₀, ψ₁ y₀.2) =
      p1Mob c (pt 1) := by
    rw [p1nsiGv_chart hAs δs h0s hmonos i₁ p₀ _ hys1]; exact hmk 1
  obtain ⟨O₀, g₀, hO₀, hx₀O₀, hg₀x₀, hg₀sol, hg₀u, hg₀s⟩ :=
    p1nsi_exists_sharp1 hAs δs h0s hmonos i₀ (p1Mob c (pt 0)) p₀ hx₀t hx₀r hyb0
      (p1nsiL1_self i₀ hyb0) hsol0
  obtain ⟨O₁, g₁, hO₁, hx₀O₁, hg₁x₀, hg₁sol, hg₁u, hg₁s⟩ :=
    p1nsi_exists_sharp1 hAs δs h0s hmonos i₁ (p1Mob c (pt 1)) p₀ hx₀t hx₀r hyb1
      (p1nsiL1_self i₁ hyb1) hsol1
  set Λ' := p1crLam τ z₀ z₁ T₁ T₂
  have hΛ'o : IsOpen Λ' := isOpen_p1crLam z₀ z₁ hTo₁ hTo₂
  set G : EX 0 → (ScBanach.const (E2 × E2)) 0 := fun x => (g₀ x, g₁ x) with hG
  have hGc : ContinuousOn G (O₀ ∩ O₁) :=
    ((hg₀s 0).continuousOn_base.mono inter_subset_left).prodMk
      ((hg₁s 0).continuousOn_base.mono inter_subset_right)
  set O := (O₀ ∩ O₁) ∩ G ⁻¹' Λ' with hOdef
  have hO : IsOpen O := hGc.isOpen_inter_preimage (hO₀.inter hO₁) hΛ'o
  set α : EX 0 → (ScBanach.const (ℂ × ℂ)) 0 := fun x => p1crAK τ μ₁ μ₂ (p1tvCh z₀ z₁ (G x))
    with hαdef
  have hGx₀ : G x₀ = (ψ₀ y₀.1, ψ₁ y₀.2) := Prod.ext hg₀x₀ hg₁x₀
  have hCh₀ : p1tvCh z₀ z₁ (G x₀) = y₀ := by
    rw [hGx₀]
    exact Prod.ext (ψ₀.left_inv hys0) (ψ₁.left_inv hys1)
  have hT₁ : t4γLam a₁ ∈ T₁ := hST₁ ha₁S
  have hT₂ : t4γLam a₂ ∈ T₂ := hST₂ ha₂S
  have hgood₀ : y₀ ∈ p1crGood τ T₁ T₂ := (p1crYs_good ha₁ ha₂ hT₁ hT₂).1
  have hx₀O : x₀ ∈ O := by
    refine ⟨⟨hx₀O₀, hx₀O₁⟩, ?_, ?_, ?_⟩
    · change (G x₀).1 ∈ ψ₀.target
      rw [hGx₀]; exact ψ₀.map_source hys0
    · change (G x₀).2 ∈ ψ₁.target
      rw [hGx₀]; exact ψ₁.map_source hys1
    · rw [hCh₀]; exact hgood₀
  have hαx₀ : α x₀ = a₀ := by
    change p1crAK τ μ₁ μ₂ (p1tvCh z₀ z₁ (G x₀)) = _
    rw [hCh₀]
    exact p1crAK_Ys ha₁ ha₂ hT₁ hT₂ (hμl₁ a₁ ha₁S) (hμl₂ a₂ ha₂S)
  have hsolα : ∀ x ∈ O, (α x).1 ∈ t4kΛ ∧ (α x).2 ∈ t4kΛ ∧
      P1prop11Mk hAs δs h0s hmonos τ c p₀ x (α x) := by
    intro x hx
    obtain ⟨⟨hx0, hx1⟩, ht0, ht1, hgood⟩ := hx
    obtain ⟨haS₁, haS₂, e0, e1⟩ := p1crAK_spec hSΛ₁' hSΛ₂' hμT₁ hμT₂ hμr₁ hμr₂ hgood
    refine ⟨hSΛ₁' haS₁, hSΛ₂' haS₂, fun l => ?_⟩
    fin_cases l
    · change p1Mob (p1nsiCf p₀ x.1) (p1SmEx (p1H0Sec hAs δs h0s hmonos x.2.1)
        (p1csThi τ (p1crAK τ μ₁ μ₂ (p1tvCh z₀ z₁ (G x))).1
          (p1crAK τ μ₁ μ₂ (p1tvCh z₀ z₁ (G x))).2 (pt 0))) = p1Mob c (pt 0)
      rw [e0]
      have ht0 : g₀ x ∈ ψ₀.target := ht0
      have hgv := (hg₀sol x hx0).2
      have hsrc : ψ₀.symm (g₀ x) ∈ ψ₀.source := ψ₀.map_target ht0
      rw [← ψ₀.right_inv ht0, p1nsiGv_chart hAs δs h0s hmonos i₀ p₀ x hsrc] at hgv
      exact hgv
    · change p1Mob (p1nsiCf p₀ x.1) (p1SmEx (p1H0Sec hAs δs h0s hmonos x.2.1)
        (p1csThi τ (p1crAK τ μ₁ μ₂ (p1tvCh z₀ z₁ (G x))).1
          (p1crAK τ μ₁ μ₂ (p1tvCh z₀ z₁ (G x))).2 (pt 1))) = p1Mob c (pt 1)
      rw [e1]
      have ht1 : g₁ x ∈ ψ₁.target := ht1
      have hgv := (hg₁sol x hx1).2
      have hsrc : ψ₁.symm (g₁ x) ∈ ψ₁.source := ψ₁.map_target ht1
      rw [← ψ₁.right_inv ht1, p1nsiGv_chart hAs δs h0s hmonos i₁ p₀ x hsrc] at hgv
      exact hgv
  -- uniqueness near `a₀`
  have hc0 := p1prop11_continuousAt_thi τ ha₁ ha₂ (pt 0)
  have hc1 := p1prop11_continuousAt_thi τ ha₁ ha₂ (pt 1)
  have hev0 : ∀ᶠ u in 𝓝 a₀, p1csThi τ u.1 u.2 (pt 0) ∈ ψ₀.source :=
    hc0.eventually ((isOpen_extChartAt_source _).mem_nhds hys0)
  have hev1 : ∀ᶠ u in 𝓝 a₀, p1csThi τ u.1 u.2 (pt 1) ∈ ψ₁.source :=
    hc1.eventually ((isOpen_extChartAt_source _).mem_nhds hys1)
  have hev0' : ∀ᶠ u in 𝓝 a₀,
      ψ₀ (p1csThi τ u.1 u.2 (pt 0)) ∈ p1nsiL1 (A := As) i₀ (ψ₀ y₀.1) :=
    ((continuousAt_extChartAt' hys0).comp_of_eq hc0 rfl).eventually
      (isOpen_ball.mem_nhds (p1nsiL1_self i₀ hyb0))
  have hev1' : ∀ᶠ u in 𝓝 a₀,
      ψ₁ (p1csThi τ u.1 u.2 (pt 1)) ∈ p1nsiL1 (A := As) i₁ (ψ₁ y₀.2) :=
    ((continuousAt_extChartAt' hys1).comp_of_eq hc1 rfl).eventually
      (isOpen_ball.mem_nhds (p1nsiL1_self i₁ hyb1))
  have hevS₁ : ∀ᶠ u in 𝓝 a₀, u.1 ∈ S₁ :=
    continuous_fst.continuousAt.eventually (hSo₁.mem_nhds ha₁S)
  have hevS₂ : ∀ᶠ u in 𝓝 a₀, u.2 ∈ S₂ :=
    continuous_snd.continuousAt.eventually (hSo₂.mem_nhds ha₂S)
  have huniq : ∀ᶠ u in 𝓝 a₀, ∀ x ∈ O, P1prop11Mk hAs δs h0s hmonos τ c p₀ x u → α x = u := by
    filter_upwards [hev0, hev1, hev0', hev1', hevS₁, hevS₂] with u h0 h1 h0' h1' hS₁ hS₂ x hx hm
    have e0 : g₀ x = ψ₀ (p1csThi τ u.1 u.2 (pt 0)) := by
      refine (hg₀u x hx.1.1 _ h0' ?_).symm
      rw [p1nsiGv_chart hAs δs h0s hmonos i₀ p₀ _ h0]; exact hm 0
    have e1 : g₁ x = ψ₁ (p1csThi τ u.1 u.2 (pt 1)) := by
      refine (hg₁u x hx.1.2 _ h1' ?_).symm
      rw [p1nsiGv_chart hAs δs h0s hmonos i₁ p₀ _ h1]; exact hm 1
    have hCh : p1tvCh z₀ z₁ (G x) = p1crYs τ u.1 u.2 := by
      change p1tvCh z₀ z₁ (g₀ x, g₁ x) = _
      rw [e0, e1]
      exact Prod.ext (ψ₀.left_inv h0) (ψ₁.left_inv h1)
    change p1crAK τ μ₁ μ₂ (p1tvCh z₀ z₁ (G x)) = u
    rw [hCh]
    exact p1crAK_Ys (hSΛ₁' hS₁) (hSΛ₂' hS₂) (hST₁ hS₁) (hST₂ hS₂) (hμl₁ u.1 hS₁)
      (hμl₂ u.2 hS₂)
  -- sc-smoothness
  have hOd : IsScDomain EX O := p1nfi_isScDomain hO
  have hAE := isScSmooth_of_contDiffOn_const_finiteDim (F := ScBanach.const (ℂ × ℂ))
    (p1nfi_isScDomain hΛ'o) (contDiffOn_p1crAE (τ := τ) z₀ z₁ hTo₁ hTo₂ hμs₁ hμs₂)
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

/-! ## The limit of the image of the overlap at a corner chart -/

section Lim

variable {C : NTChart chain3 ntCentre3} {h1 : ∀ j, C.A.s0 j = 1} {hL : C.L = p1NLoc}
  {hβ : IsCutoff stdCutoff} {κ : p1Conf3} {r : ℝ} {hR : P1coRad C κ r}
  {hD : P1csgRad C r} {τ : Equiv.Perm (Fin 3)}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hC : p1cuOb C hβ hR τ ⊆ ⋃ i, Ob i}
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (C.δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦC" => p1cstT C h1 hL hβ hR hD τ hC (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)
set_option quotPrecheck false in
local notation "EX" => (ScBanach.const (E2 × E2 × E2)).prod (p1H0 hAs δs h0s hmonos)

/-- **At a point of the overlap the target map at `x(τ q)` (chart at any `p₀`) read through
`S_{a₁}` is the glued map of `q`.** -/
theorem p1prop11_tg_eq {q : (ΦC).O} (hq : q ∈ p1nstV ΦC Φs) (p₀ : p1Conf3)
    (hp : (p1nstTau ΦC Φs q).1 ∈ (extChartAt p1I3 p₀).source) (y : S2) :
    p1cvTg τ κ p₀ (p1cstA q).1 (p1cstA q).2 (p1nstX hr' hrR' h₂ p₀ (p1nstTau ΦC Φs q)).1
        (p1H0Sec hAs δs h0s hmonos (p1nstX hr' hrR' h₂ p₀ (p1nstTau ΦC Φs q)).2.1)
        (p1tsS (p1cstA q).1 y) =
      p1cstGl q y := by
  set z₀ := p1nstTau ΦC Φs q
  obtain ⟨ha₁, ha₂⟩ := p1cst_V_ne_zero hr' hrR' h₂ hq
  have hgl := (p1cst_tau_iff_gl hr' hrR' h₂ q ha₁ ha₂ z₀).1 ⟨hq, rfl⟩
  have hW : p1cstWq τ (p1cstQ q) ha₁ ha₂ = p1csW τ (p1cstA q).2 := p1cstW_eq_csW τ _ _ _ _
  have hcf : p1nsiCf p₀ (extChartAt p1I3 p₀ z₀.1) = z₀.1 := (extChartAt p1I3 p₀).left_inv hp
  set W := p1csW τ (p1cstA q).2
  have e1 := p1cvTg_Th τ κ p₀ (p1cstA q).1 (p1cstA q).2 (extChartAt p1I3 p₀ z₀.1)
    (p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos z₀).1) (p1MobInv W y)
  have hth : p1csThm τ (p1cstA q).1 (p1cstA q).2 (p1MobInv W y) = p1tsS (p1cstA q).1 y := by
    rw [p1csThm, p1csTh, p1Mob_p1MobInv]
  rw [hcf, hth] at e1
  have e2 := hgl (p1MobInv W y)
  rw [hW, p1Mob_p1MobInv] at e2
  change p1cvTg τ κ p₀ (p1cstA q).1 (p1cstA q).2 (extChartAt p1I3 p₀ z₀.1)
    (p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos z₀).1) (p1tsS (p1cstA q).1 y) = _
  rw [e1]
  exact e2.symm

end Lim

end GWMemoir
