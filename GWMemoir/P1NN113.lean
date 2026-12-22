import GWMemoir.P1NN112

/-!
# The lift between two ghost-bubble charts across `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 (p. 58),
Lemma 3.15 and Proposition 3.39 (pp. 73, 94).

Let `c, c'` be two centres, `g = M_{c'}⁻¹ ∘ M_c` the change of target, and `x₀, x₀' ∈ E_{u₀}` with
`M_{c'} ∘ exp(η_{x₀'}) = M_c ∘ exp(η_{x₀}) ∘ D_Q` on the nodal domain, `D_Q = μ_Q ⊔ id`.

* `P1ng1Lift`: the lift near `(0, x₀)` with all of its data: the inverse function `h`, the point
  `χ(Q(x)) = Z(v x)`, the parameter map `P(a, x) = (a′, v x)` (`GWMemoir.p1nexPar`), the domain maps
  `D_κ = M_{p(κ)}` of the main sphere (`GWMemoir.p1nf4Cf`) and `C_κ` of the ghost sphere
  (`GWMemoir.p1ng1Cg`), the inverse neck maps (`GWMemoir.P1ng1NeckForm`), and the relations
  `⊕_{a′} exp(η′) = g ∘ ⊕_a exp(η) ∘ D_κ` for `a ≠ 0` and
  `exp(η′) = g ∘ exp(η) ∘ (D_κ ⊔ id)` for `a = 0`;
* **`p1ng1_lift_full`**: the lift exists when `Q` is moved sc-smoothly (`P1ng1Moved`, by
  `GWMemoir.p1ng1_moved`), `χ(Q)` is not the pole of `1 + (Λ(0, z) - 1) i`, and `Λ(0, χ(Q))` lies in
  the slit plane.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- The change of target `M_{c'}⁻¹ ∘ M_c`. -/
def p1ng1Tg (c c' : p1Conf3) (y : S2) : S2 := p1MobInv c' (p1Mob c y)

lemma contMDiff_p1ng1Tg (c c' : p1Conf3) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (p1ng1Tg c c') :=
  (contMDiff_p1MobInv_left c').comp (contMDiff_p1Mob_left c)

/-- **The positions `Q` with `1 + (Λ(0, z) - 1) i ≠ 0` and `Λ(0, z)` in the slit plane**,
`z = χ(Q)`. -/
def P1ng1Good (Q : S2) : Prop :=
  p1ncLfDen 0 (nodeU_chart Q) ≠ 0 ∧ p1ncLfLam 0 (nodeU_chart Q) ∈ Complex.slitPlane

section Lift

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hGC : GlueCharts A) (hσD : P1NSigDisc A) (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) (hs1 : ∀ j, A.s0 j = 1)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- **A lift near `(0, x₀)` with its data.**  `V ∋ (0, x₀)` is open, `F(a, x) = (a′, η′)` is
sc-smooth on `V`; `P = p1nexPar Z v`. -/
structure P1ng1Lift (c c' : p1Conf3) (N₂ : Set (EU 0)) (x₀ x₀' : EU 0) (h : ℂ × ℂ → ℂ) (z₀ : ℂ)
    (ρ : ℝ) (Z : E2 → ℂ) (v : EU 0 → E2) (V : Set (((ScBanach.const ℂ).prod EU) 0))
    (F : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0) : Prop where
  rho_pos : 0 < ρ
  inv : p1nexIB z₀ h ρ
  h_smooth : ∀ x ∈ Metric.ball ((0 : ℂ), z₀) ρ, ContDiffAt ℝ ∞ h x
  Z_smooth : ContDiff ℝ ∞ Z
  Z_base : Z (v x₀) = z₀
  isOpen : IsOpen V
  mem : ((0 : ℂ), x₀) ∈ V
  smooth : IsScSmooth V F
  base : F ((0 : ℂ), x₀) = ((0 : ℂ), x₀')
  /-- The parameter map is sc-smooth. -/
  par_smooth : IsScSmooth (F := ScBanach.const (ℂ × E2)) V (p1nexPar Z v)
  /-- The domain maps are the inverse neck maps on the necks. -/
  neck : P1ng1NeckForm h Z z₀ ρ (v x₀) (p1nexPar Z v) V
  fst : ∀ q ∈ V, (F q).1 = (p1nexPar Z v q).1
  fst_lt : ∀ q ∈ V, ‖(F q).1‖ < saA1 hGC
  snd_mem : ∀ q ∈ V, (F q).2 ∈ N₂
  proj : ∀ q ∈ V, p1NProj hA δ h0 hmono hD hGC hσD hβ (F q).1 (F q).2 = (F q).2
  memD : ∀ q ∈ V, p1nexPar Z v q ∈ p1nf4LamC h Z (Metric.ball ((0 : ℂ), z₀) ρ)
  memC : ∀ q ∈ V, p1nexPar Z v q ∈ p1ng1LamG h Z z₀ ρ
  /-- The two gluing parameters. -/
  par_eq : ∀ q ∈ V, sdnl_cZ q.1 = h (sdnl_cZ (F q).1, Z (v q.2))
  zero_iff : ∀ q ∈ V, q.1 = 0 ↔ (F q).1 = 0
  /-- The relation on the main sphere over `a = 0`. -/
  rel_zero_main : ∀ q ∈ V, q.1 = 0 → ∀ y, p1NPre p1NLoc (ηe (F q).2) (Sum.inl y) =
    p1ng1Tg c c' (p1NPre p1NLoc (ηe q.2) (Sum.inl (p1Mob (p1nf4Cf h Z (p1nexPar Z v q)) y)))
  /-- The relation on the ghost sphere over `a = 0`. -/
  rel_zero_ghost : ∀ q ∈ V, q.1 = 0 → ∀ y, p1NPre p1NLoc (ηe (F q).2) (Sum.inr y) =
    p1ng1Tg c c' (p1NPre p1NLoc (ηe q.2) (Sum.inr y))
  /-- The ghost domain map is the identity over `a = 0`. -/
  ghost_zero : ∀ q ∈ V, q.1 = 0 → ∀ y, p1Mob (p1ng1Cg h Z (p1nexPar Z v q)) y = y
  /-- The relation of the glued maps over `a ≠ 0`. -/
  rel_ne : ∀ q ∈ V, q.1 ≠ 0 → ∀ y, p1NGl β (F q).1 (p1NPre p1NLoc (ηe (F q).2)) y =
    p1ng1Tg c c' (p1NGl β q.1 (p1NPre p1NLoc (ηe q.2))
      (p1Mob (p1nf4Cf h Z (p1nexPar Z v q)) y))
  /-- The two domain maps correspond through the gluing identifications
  `I_c(χ⁻¹ z) = χ⁻¹(c / z)`. -/
  conj : ∀ q ∈ V, q.1 ≠ 0 → ∀ y,
    p1Mob (p1nf4Cf h Z (p1nexPar Z v q)) (nodeSaMfd_mob 0 (sdnl_cZ (F q).1) 1 0 y) =
      nodeSaMfd_mob 0 (sdnl_cZ q.1) 1 0 (p1Mob (p1ng1Cg h Z (p1nexPar Z v q)) y)

include hW hδ hs1 hδ0 in
/-- **The lift between two ghost-bubble charts near a point of `a = 0`.** -/
theorem p1ng1_lift_full {c c' : p1Conf3} {x₀ x₀' : EU 0} {Q : S2} (hQ0 : Q ≠ pt 0)
    (hQ2 : Q ≠ pt 2) (hQg : P1ng1Good Q)
    (hmov : P1ng1Moved hA δ h0 hmono hD c (p1Pt c' 1) x₀ Q)
    {N₁ N₂ : Set (EU 0)} (hN₁o : IsOpen N₁) (hN₂o : IsOpen N₂)
    (hadm₁ : ∀ x ∈ N₁, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (ηe x) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (ηe x) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4)
    (hr₀ : x₀ ∈ N₁) (hr₀' : x₀' ∈ N₂)
    (hrel : ∀ y, p1nnU0 c' x₀' (Sum.inl y) = p1nnU0 c x₀ (Sum.inl (p1nnMu Q hQ0 hQ2 y)))
    (hrelg : ∀ y, p1nnU0 c' x₀' (Sum.inr y) = p1nnU0 c x₀ (Sum.inr y)) :
    ∃ (h : ℂ × ℂ → ℂ) (ρ : ℝ) (Z : E2 → ℂ) (v : EU 0 → E2)
      (V : Set (((ScBanach.const ℂ).prod EU) 0))
      (F : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0),
      P1ng1Lift hA hD hGC hσD hβ c c' N₂ x₀ x₀' h (nodeU_chart Q) ρ Z v V F := by
  obtain ⟨Ux, v, Z, hUxo, hx₀U, hvc, hvs, hZ, hZQ, hpt⟩ := hmov
  set z₀ := nodeU_chart Q with hz₀
  have hZ0 : Z (v x₀) = z₀ := by rw [hz₀, ← hZQ, nodeSa_chi_chi_symm]
  have hz0 : z₀ ≠ 0 := fun h => hQ2 (by
    rw [← hZQ, hZ0, h, nodeSa_chi_symm_zero])
  have hl : p1ncLfLam 0 z₀ ≠ 0 := Complex.slitPlane_ne_zero hQg.2
  obtain ⟨h, ρ, hρ, hIB, hh⟩ := p1ng1_inv_ball hz0 hQg.1 hl hQg.2
  have hκ : ((0 : ℂ), v x₀) ∈ p1nf4LamC h Z (Metric.ball ((0 : ℂ), z₀) ρ) := by
    have h00 : h ((0 : ℂ), z₀) = 0 := ((hIB _ (mem_ball_self hρ)).2 rfl).1
    have e : (sdnl_cZ ((0 : ℂ), v x₀).1, Z ((0 : ℂ), v x₀).2) = ((0 : ℂ), z₀) := by
      rw [sdnl_cZ_zero, hZ0]
    refine ⟨by rw [e]; exact mem_ball_self hρ, ?_, ?_, ?_, ?_, ?_⟩
    · change ‖sdnl_cZ 0‖ < 1; rw [sdnl_cZ_zero, norm_zero]; exact one_pos
    · rw [e, h00, norm_zero]; exact one_pos
    · rw [e, h00]; change Z (v x₀) ≠ 0; rw [hZ0]; exact hz0
    · rw [e, h00]; change p1ncLfLam 0 (Z (v x₀)) ≠ 0; rw [hZ0]; exact hl
    · rw [e, h00]; change p1ncLfDen 0 (Z (v x₀)) ≠ 0; rw [hZ0]; exact hQg.1
  have hinv : ∀ y w, p1Mob c' y = p1Mob c w → y = p1ng1Tg c c' w := fun y w e => by
    rw [p1ng1Tg, ← e, p1MobInv_p1Mob]
  have hg := contMDiff_p1ng1Tg c c'
  have hrel' : ∀ y, p1NPre p1NLoc (ηe x₀') (Sum.inl y) = p1ng1Tg c c'
      (p1NPre p1NLoc (ηe x₀) (Sum.inl (p1Mob (p1nf4Cf h Z ((0 : ℂ), v x₀)) y))) := fun y => by
    rw [p1ng1_cf_zero hIB hκ hQ0 hQ2 hZQ y]
    exact hinv _ _ (hrel y)
  have hrelg' : ∀ y, p1NPre p1NLoc (ηe x₀') (Sum.inr y) = p1ng1Tg c c'
      (p1NPre p1NLoc (ηe x₀) (Sum.inr y)) := fun y => hinv _ _ (hrelg y)
  -- the extension of the change of target
  have hc0 : Continuous fun y : S2 => p1NPre p1NLoc (ηe x₀) (Sum.inr y) :=
    (p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD x₀).1).comp continuous_inr
  have hcφ : Continuous fun y : S2 => φp (p1NPre p1NLoc (ηe x₀) (Sum.inr y)) :=
    (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) (pt 2 : S2)).comp_continuous hc0
      fun y => p1ng1_inr_source _ y
  obtain ⟨O, Ge, hOo, hKO, hGe, hOs, hO⟩ := p1ng1_exists_ext hg
    (K := range fun y : S2 => φp (p1NPre p1NLoc (ηe x₀) (Sum.inr y)))
    (isCompact_range hcφ) (by
      rintro _ ⟨y, rfl⟩
      simp only
      rw [(φp).left_inv (p1ng1_inr_source _ y), ← hrelg']
      exact p1ng1_inr_source _ y)
  obtain ⟨V, hVo, h0V, F, hF, hF0, hPs, hneck, hV⟩ := p1ng1_lift_core hA hD hGC hσD hδ0 hδ hW hs1
    hβ hg hOo hGe hOs hO hz0 hQg.1 hl hρ hIB hh hZ hUxo hvc hvs (x₀' := x₀') hx₀U hZ0 hκ
    (fun x hx => by
      have h1 : p1Mob c (p1NPre p1NLoc (ηe x) (Sum.inl (nodeU_chart.symm (Z (v x))))) =
        p1Pt c' 1 := hpt x hx
      rw [p1ng1Tg, h1]
      exact p1MobInv_eval c' 1)
    hN₁o hN₂o hadm₁ hadm₂ hr₀ hr₀' (fun y => hKO (mem_range_self y)) hrel' hrelg'
    (p1ng1_margin hA δ h0 hmono hD hg.continuous (p1ng1_cf_zero_fix hIB hκ).2 hrel')
  refine ⟨h, ρ, Z, v, V, F, ?_⟩
  exact
    { rho_pos := hρ
      inv := hIB
      h_smooth := hh
      Z_smooth := hZ
      Z_base := hZ0
      isOpen := hVo
      mem := h0V
      smooth := hF
      base := hF0
      par_smooth := hPs
      neck := hneck
      fst := fun q hq => (hV q hq).2.2.2.1
      fst_lt := fun q hq => (hV q hq).2.1
      snd_mem := fun q hq => (hV q hq).2.2.1
      proj := fun q hq => (hV q hq).2.2.2.2.2.2.1
      memD := fun q hq => (hV q hq).2.2.2.2.1
      memC := fun q hq => (hV q hq).2.2.2.2.2.1
      par_eq := fun q hq => (hV q hq).2.2.2.2.2.2.2.1
      zero_iff := fun q hq => (hV q hq).2.2.2.2.2.2.2.2.1
      rel_zero_main := fun q hq h0 y => ((hV q hq).2.2.2.2.2.2.2.2.2.1 h0 y).1
      rel_zero_ghost := fun q hq h0 y => ((hV q hq).2.2.2.2.2.2.2.2.2.1 h0 y).2
      ghost_zero := fun q hq hq0 y => by
        obtain ⟨a, x⟩ := q
        obtain rfl : a = 0 := hq0
        have hpx : p1nexPar Z v (((0 : ℂ), x) : ((ScBanach.const ℂ).prod EU) 0) =
          ((0 : ℂ), v x) := p1nexPar_zero Z v x
        have hC := (hV _ hq).2.2.2.2.2.1.1
        rw [hpx] at hC ⊢
        exact (p1ng1_cg_zero (h := h) (Z := Z) hIB (v := v x) (by
          change dist ((sdnl_cZ 0, Z (v x)) : ℂ × ℂ) _ < ρ at hC
          rwa [sdnl_cZ_zero] at hC)).2 y
      rel_ne := fun q hq h0 y => (hV q hq).2.2.2.2.2.2.2.2.2.2 h0 y
      conj := fun q hq hq0 y => by
        have hF1 := (hV q hq).2.2.2.1
        have ha' : (p1nexPar Z v q).1 ≠ 0 := fun e =>
          hq0 ((hV q hq).2.2.2.2.2.2.2.2.1.2 (hF1.trans e))
        have h1 := p1ng1_ghost_conj hIB (hV q hq).2.2.2.2.1 ha' y
        have h2 : h (p1ng1X Z (p1nexPar Z v q)) = sdnl_cZ q.1 := by
          rw [(hV q hq).2.2.2.2.2.2.2.1, hF1]; rfl
        rw [h2] at h1
        rw [hF1]; exact h1 }

end Lift

end GWMemoir
