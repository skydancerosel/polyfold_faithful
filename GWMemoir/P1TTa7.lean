import GWMemoir.P1TTa6
import GWMemoir.P1NN115

/-!
# The lift between two charts at `D₁₂₃` across `a = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 (p. 58),
Lemma 3.15 and Proposition 3.39 (pp. 73, 94).

Let `c, c'` be two centres, `λ, λ′ ≠ 0`, `g = M_{c'}⁻¹ ∘ M_c`, and let `x₀, x₀' ∈ E_{u₀}` satisfy
`M_{c'} ∘ exp(η_{x₀'}) = M_c ∘ exp(η_{x₀}) ∘ (D₀ ⊔ C₀)` with a Möbius map `D₀` fixing `e₂` and
`C₀(χ⁻¹ z) = χ⁻¹(λz/λ′)`.

* `P1ttRel0`: this relation;
* `P1ttLift`: the lift near `(0, x₀)` with all of its data: the parameters `v(x) = (σ, τ)`, the parameter
  map `P(a, x) = (a′, v x)` (`GWMemoir.p1ttPar`), the domain maps `D` (`GWMemoir.p1ttCf`) and `C`
  (`GWMemoir.p1ttCg`), and the relations for `a = 0` and `a ≠ 0`;
* `P1ttLift.marks`: the images of the marked points of the ghost sphere, with the cross-ratio
  `κ′ = κ + (κ − 1)τc(a′)/λ′` (`p1ttKp`);
* **`p1tt_lift_full`**: the lift from the parameters `v`;
* **`p1tt_lift`**: the lift for `‖x₀‖ < r₁`, `‖x₀'‖ < r₂(c')`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (IsCutoff glLength)
open GWMemoir.Neck.Trans257

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- The zero coefficient `κ₁`. -/
abbrev p1ttK1 : ℂ × ℂ × ℂ → ℂ := fun _ => 0

/-- **The domain map of the main sphere**, `D : 1/u ↦ 1/(e^{2πσ}(u + τ))`. -/
abbrev p1ttD (p : ℂ × ℂ × ℂ) : S2 → S2 := p1Mob (p1ttCf p1ttK1 p1ttK2 p1ttDp p)

/-- **The domain map of the ghost sphere**, `C : z ↦ λ(z + τc′)/(λ′ + τc′)`. -/
abbrev p1ttC (l l' : ℂ) (p : ℂ × ℂ × ℂ) : S2 → S2 :=
  p1Mob (p1ttCg p1ttK1 p1ttK2 (p1ttDm l l') p)

/-- **The cross-ratio of the second chart**, `κ′ = κ + (κ − 1)τc′/λ′`. -/
def p1ttKp (l' : ℂ) (p : ℂ × ℂ × ℂ) (κ : ℂ) : ℂ := κ + (κ - 1) * (p.2.2 * sdnl_cZ p.1 / l')

lemma p1tt_mem_La' (p : ℂ × ℂ × ℂ) : p ∈ p1ttLa (W := ℂ × ℂ) p1ttK1 p1ttK2 := by
  change (1 : ℂ) - 0 * _ * _ ≠ 0
  rw [zero_mul, zero_mul, sub_zero]; exact one_ne_zero

/-- `D(e₀)` in the coordinate `1/χ`. -/
lemma p1ttD_pt0 (p : ℂ × ℂ × ℂ) :
    p1ttD p (pt 0) = p1ttU (Complex.exp (2 * Real.pi * p.2.1) * (1 + p.2.2)) := by
  rw [← p1ttU_one]; exact p1tt_cf_U p 1

/-- `D` depends on `w = (σ, τ)` only. -/
lemma p1ttD_indep (a a' : ℂ) (w : ℂ × ℂ) : p1ttD (a, w) = p1ttD (a', w) := by
  refine p1tt_mob_ext fun i => ?_
  fin_cases i
  · exact (p1ttD_pt0 (a, w)).trans (p1ttD_pt0 (a', w)).symm
  · change p1ttD _ (pt 1) = p1ttD _ (pt 1)
    rw [← p1ttU_negI]
    exact (p1tt_cf_U (a, w) _).trans (p1tt_cf_U (a', w) _).symm
  · exact (p1tt_cf_pt2 (a, w)).trans (p1tt_cf_pt2 (a', w)).symm

/-- Over `a′ = 0` the ghost map is `z ↦ λz/λ′`. -/
lemma p1ttC_zero {l l' : ℂ} (hl : l ≠ 0) (hl' : l' ≠ 0) {p : ℂ × ℂ × ℂ} (hp : p.1 = 0) (z : ℂ) :
    p1ttC l l' p (nodeU_chart.symm z) = nodeU_chart.symm (l / l' * z) := by
  have h0 : p.2.2 * sdnl_cZ p.1 = 0 := by rw [hp, sdnl_cZ_zero, mul_zero]
  have h := (p1tt_exp_dm hl hl' (p := p) (by rw [h0, zero_div, norm_zero]; norm_num)).2
  rw [p1ttC, p1tt_cg_zero hp rfl, h, h0, add_zero]

/-- The ghost maps fix `−e₂`. -/
lemma p1ttC_neg {l l' : ℂ} (hl : l ≠ 0) (hl' : l' ≠ 0) {p : ℂ × ℂ × ℂ} (hp : p.1 = 0) :
    p1ttC l l' p (-pt 2) = -pt 2 :=
  (p1tt_cg_marks hl hl' (p := p) (by
    rw [hp, sdnl_cZ_zero, mul_zero, zero_div, norm_zero]; norm_num) 0).1

section Lift

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (hD : P1NDense hA δ h0 hmono)
  (hGC : GlueCharts A) (hσD : P1NSigDisc A) (hδ0 : 0 < δ 0) (hδ : ∀ m, δ m < 2 * Real.pi)
  {κw Dw : ℝ} (hW : P1ndtWt δ κw Dw) (hs1 : ∀ j, A.s0 j = 1)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD

/-- **The relation over `a = 0`** of two charts at `D₁₂₃`, with the Möbius map `M_e` of the main
sphere fixing the node and `z ↦ λz/λ′` on the ghost sphere. -/
def P1ttRel0 (l l' : ℂ) (c c' : p1Conf3) (x x' : EU 0) (e : p1Conf3) : Prop :=
  p1Mob e (pt 2) = pt 2 ∧
    (∀ y, p1nnU0 c' x' (Sum.inl y) = p1nnU0 c x (Sum.inl (p1Mob e y))) ∧
    ∀ z, p1nnU0 c' x' (Sum.inr (nodeU_chart.symm z)) =
      p1nnU0 c x (Sum.inr (nodeU_chart.symm (l / l' * z)))

/-- **A lift near `(0, x₀)` with its data.**  `V ∋ (0, x₀)` is open, `F(a, x) = (a′, η′)` is
sc-smooth on `V`; `P = p1ttPar (p1ttA l l') v`, `P(a, x) = (a′, v x)`. -/
structure P1ttLift (l l' : ℂ) (c c' : p1Conf3) (N₂ : Set (EU 0)) (x₀ x₀' : EU 0)
    (v : EU 0 → ℂ × ℂ) (M : ℝ) (Vw : Set (ℂ × ℂ)) (N : Set (ℂ × ℂ × ℂ))
    (V : Set (((ScBanach.const ℂ).prod EU) 0))
    (F : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0) : Prop where
  coef : P1ttCoef (v x₀) (p1ttB l l') p1ttK1 p1ttK2 p1ttDp (p1ttDm l l') (p1ttA l l') M Vw N
  isOpen : IsOpen V
  mem : ((0 : ℂ), x₀) ∈ V
  smooth : IsScSmooth V F
  base : F ((0 : ℂ), x₀) = ((0 : ℂ), x₀')
  /-- The parameter map is sc-smooth. -/
  par_smooth : IsScSmooth (F := ScBanach.const (ℂ × ℂ × ℂ)) V (p1ttPar (p1ttA l l') v)
  /-- The parameters lie in the domain of the neck data. -/
  neck : ∃ (ε h₁ : ℝ) (_ : p1ttHyp ε Vw h₁ (p1ttB l l') p1ttK1 p1ttK2 p1ttDp (p1ttDm l l') M),
    ∀ q ∈ V, p1ttPar (p1ttA l l') v q ∈ tr257_dom ε Vw
  fst : ∀ q ∈ V, (F q).1 = (p1ttPar (p1ttA l l') v q).1
  fst_lt : ∀ q ∈ V, ‖(F q).1‖ < saA1 hGC
  snd_mem : ∀ q ∈ V, (F q).2 ∈ N₂
  proj : ∀ q ∈ V, p1NProj hA δ h0 hmono hD hGC hσD hβ (F q).1 (F q).2 = (F q).2
  small : ∀ q ∈ V, ‖(v q.2).2 * sdnl_cZ (p1ttPar (p1ttA l l') v q).1 / l'‖ ≤ 1 / 2
  zero_iff : ∀ q ∈ V, q.1 = 0 ↔ (F q).1 = 0
  /-- The two gluing parameters. -/
  par_eq : ∀ q ∈ V, sdnl_cZ q.1 = Complex.exp (2 * Real.pi *
    (p1ttDm l l' (p1ttPar (p1ttA l l') v q) - p1ttDp (p1ttPar (p1ttA l l') v q))) *
      sdnl_cZ (F q).1
  /-- The sections vanish at `inl e₀`. -/
  eta_zero : ∀ q ∈ V, ηe (F q).2 (Sum.inl (pt 0)) = 0
  /-- The relation on the main sphere over `a = 0`. -/
  rel_zero_main : ∀ q ∈ V, q.1 = 0 → ∀ y, p1NPre p1NLoc (ηe (F q).2) (Sum.inl y) =
    p1ng1Tg c c' (p1NPre p1NLoc (ηe q.2) (Sum.inl (p1ttD (p1ttPar (p1ttA l l') v q) y)))
  /-- The relation on the ghost sphere over `a = 0`. -/
  rel_zero_ghost : ∀ q ∈ V, q.1 = 0 → ∀ y, p1NPre p1NLoc (ηe (F q).2) (Sum.inr y) =
    p1ng1Tg c c' (p1NPre p1NLoc (ηe q.2) (Sum.inr (p1ttC l l' (p1ttPar (p1ttA l l') v q) y)))
  /-- The relation of the glued maps over `a ≠ 0`. -/
  rel_ne : ∀ q ∈ V, q.1 ≠ 0 → ∀ y, p1NGl β (F q).1 (p1NPre p1NLoc (ηe (F q).2)) y =
    p1ng1Tg c c' (p1NGl β q.1 (p1NPre p1NLoc (ηe q.2)) (p1ttD (p1ttPar (p1ttA l l') v q) y))
  /-- The two domain maps correspond through the gluing identifications
  `I_c(χ⁻¹ z) = χ⁻¹(c / z)`. -/
  conj : ∀ q ∈ V, q.1 ≠ 0 → ∀ y,
    p1ttD (p1ttPar (p1ttA l l') v q) (p1ng1Inv (nodeSa_c (F q).1) y) =
      p1ng1Inv (nodeSa_c q.1) (p1ttC l l' (p1ttPar (p1ttA l l') v q) y)

variable {hA hD hGC hσD hβ}

/-- **The images of the marked points of the ghost sphere under the ghost map.** -/
theorem P1ttLift.marks {l l' : ℂ} (hl : l ≠ 0) (hl' : l' ≠ 0) {c c' : p1Conf3} {N₂ : Set (EU 0)}
    {x₀ x₀' : EU 0} {v : EU 0 → ℂ × ℂ} {M : ℝ} {Vw : Set (ℂ × ℂ)} {N : Set (ℂ × ℂ × ℂ)}
    {V : Set (((ScBanach.const ℂ).prod EU) 0)}
    {F : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0}
    (L : P1ttLift hA hD hGC hσD hβ l l' c c' N₂ x₀ x₀' v M Vw N V F)
    {q : ((ScBanach.const ℂ).prod EU) 0} (hq : q ∈ V) (κ : ℂ) :
    p1ttC l l' (p1ttPar (p1ttA l l') v q) (-pt 2) = -pt 2 ∧
    p1ttC l l' (p1ttPar (p1ttA l l') v q) (nodeU_chart.symm l') = nodeU_chart.symm l ∧
    p1ttC l l' (p1ttPar (p1ttA l l') v q)
      (nodeU_chart.symm (l' * p1ttKp l' (p1ttPar (p1ttA l l') v q) κ)) =
        nodeU_chart.symm (l * κ) :=
  p1tt_cg_marks hl hl' (p := p1ttPar (p1ttA l l') v q) (L.small q hq) κ

variable (hA hD hGC hσD hβ)

/-- `exp(η)(inl y) = y` gives `η(inl y) = 0`. -/
lemma p1tt_eta_zero_of {η : Section E2 twoSpheres} {y : S2}
    (h : p1NPre p1NLoc η (Sum.inl y) = y) : η (Sum.inl y) = 0 := by
  have h' : p1NLoc.ex ⟨y, (η (Sum.inl y) : E2)⟩ = p1NLoc.ex ⟨y, (0 : E2)⟩ :=
    h.trans (p1NLoc.ex_zero y).symm
  exact p1ng1_ex_inj y h'

include hW hδ hs1 hδ0 in
/-- **The lift between two charts at `D₁₂₃` near a point of `a = 0`**, from the parameters `v`. -/
theorem p1tt_lift_full {l l' : ℂ} (hl : l ≠ 0) (hl' : Real.exp (-2 * Real.pi) < ‖l'‖)
    {c c' : p1Conf3} {x₀ x₀' : EU 0} {e : p1Conf3} (hrel0 : P1ttRel0 hA hD l l' c c' x₀ x₀' e)
    {Ux : Set (EU 0)} {v : EU 0 → ℂ × ℂ} (hUxo : IsOpen Ux) (hx₀U : x₀ ∈ Ux)
    (hvc : ContinuousOn v Ux) (hvs : IsScSmooth (F := ScBanach.const (ℂ × ℂ)) Ux v)
    (hve : ∀ a y, p1ttD (a, v x₀) y = p1Mob e y)
    (hvp : ∀ x ∈ Ux, ∀ a, p1nnU0 c x (Sum.inl (p1ttD (a, v x) (pt 0))) = p1Pt c' 0 ∧
      p1nnU0 c x (Sum.inl (p1ttD (a, v x) (pt 1))) = p1Pt c' 1)
    {N₁ N₂ : Set (EU 0)} (hN₁o : IsOpen N₁) (hN₂o : IsOpen N₂)
    (hadm₁ : ∀ x ∈ N₁, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (ηe x) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4)
    (hadm₂ : ∀ x ∈ N₂, ∃ ζ : twoSpheres.S → E2,
      P1NGluNeck 1 (δ 0) (ηe x) ζ ∧ ∀ z, ‖ζ z‖ ≤ 1 / 4)
    (hr₀ : x₀ ∈ N₁) (hr₀' : x₀' ∈ N₂) :
    ∃ (M : ℝ) (Vw : Set (ℂ × ℂ)) (N : Set (ℂ × ℂ × ℂ)) (V : Set (((ScBanach.const ℂ).prod EU) 0))
      (F : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0),
      P1ttLift hA hD hGC hσD hβ l l' c c' N₂ x₀ x₀' v M Vw N V F := by
  have hl'0 : l' ≠ 0 := norm_pos_iff.1 ((Real.exp_pos _).trans hl')
  obtain ⟨M, Vw, N, HC, hNs⟩ := p1tt_coef hl hl' (v x₀)
  obtain ⟨he2, hrel, hrelg⟩ := hrel0
  have hinv : ∀ y w, p1Mob c' y = p1Mob c w → y = p1ng1Tg c c' w := fun y w e => by
    rw [p1ng1Tg, ← e, p1MobInv_p1Mob]
  have hg := contMDiff_p1ng1Tg c c'
  have hgpt : ∀ w i, p1Mob c w = p1Pt c' i → p1ng1Tg c c' w = pt i := fun w i h => by
    rw [p1ng1Tg, h]; exact p1MobInv_eval c' i
  have hc0 : ∀ x : EU 0, Continuous (p1NPre p1NLoc (ηe x)) := fun x =>
    p1ng1_continuous_pre (p1NEta_spec hA δ h0 hmono hD x).1
  have hrel' : ∀ y, p1NPre p1NLoc (ηe x₀') (Sum.inl y) = p1ng1Tg c c'
      (p1NPre p1NLoc (ηe x₀) (Sum.inl (p1ttD ((0 : ℂ), v x₀) y))) := fun y => by
    rw [hve]; exact hinv _ _ (hrel y)
  have hrelg' : ∀ y, p1NPre p1NLoc (ηe x₀') (Sum.inr y) = p1ng1Tg c c'
      (p1NPre p1NLoc (ηe x₀) (Sum.inr (p1ttC l l' ((0 : ℂ), v x₀) y))) := by
    refine p1ng1_eq_of_chi ((hc0 _).comp continuous_inr)
      (hg.continuous.comp ((hc0 _).comp (continuous_inr.comp
        (contMDiff_p1Mob_left _).continuous))) (F := ∅) finite_empty fun z _ => ?_
    change _ = p1ng1Tg c c' (p1NPre p1NLoc (ηe x₀) (Sum.inr (p1ttC l l' _ _)))
    rw [p1ttC_zero hl hl'0 rfl]
    exact hinv _ _ (hrelg z)
  -- the extension of the change of target
  have hcφ : Continuous fun y : S2 => φp (p1NPre p1NLoc (ηe x₀) (Sum.inr y)) :=
    (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) (pt 2 : S2)).comp_continuous
      ((hc0 _).comp continuous_inr) fun y => p1ng1_inr_source _ y
  obtain ⟨O, Ge, hOo, hKO, hGe, hOs, hO⟩ := p1ng1_exists_ext hg
    (K := range fun y : S2 => φp (p1NPre p1NLoc (ηe x₀) (Sum.inr y)))
    (isCompact_range hcφ) (by
      rintro _ ⟨y, rfl⟩
      simp only
      rw [(φp).left_inv (p1ng1_inr_source _ y)]
      have h := hrelg' (p1MobInv (p1ttCg p1ttK1 p1ttK2 (p1ttDm l l') ((0 : ℂ), v x₀)) y)
      rw [p1ttC, p1Mob_p1MobInv] at h
      rw [← h]
      exact p1ng1_inr_source _ _)
  obtain ⟨V, hVo, h0V, F, hF, hF0, hPs, ⟨ε, h₁, Hy, hdom⟩, hV⟩ := p1tt_lift_core hA hD hGC hσD hδ0
    hδ hW hs1 hβ hg hOo hGe hOs hO hUxo hvc hvs (x₀' := x₀') hx₀U HC
    (fun x hx κ _ hκ => hgpt _ 1 (by
      obtain ⟨a, w⟩ := κ
      obtain rfl : w = v x := hκ
      exact (hvp x hx a).2))
    hN₁o hN₂o hadm₁ hadm₂ hr₀ hr₀' (fun y => hKO (mem_range_self y)) hrel' hrelg'
    (p1ng1_margin hA δ h0 hmono hD hg.continuous (p1tt_cf_zero_at rfl) hrel')
  -- the point `D(e₀)`
  set d₀ : EU 0 → S2 := fun x => p1ttU (Complex.exp (2 * Real.pi * (v x).1) * (1 + (v x).2))
    with hd₀
  have hd₀c : ContinuousOn d₀ Ux := by
    have h1 : Continuous fun w : ℂ × ℂ => p1ttU (Complex.exp (2 * Real.pi * w.1) * (1 + w.2)) :=
      contMDiff_p1ttU.continuous.comp ((Complex.continuous_exp.comp
        (continuous_const.mul continuous_fst)).mul (continuous_const.add continuous_snd))
    exact h1.comp_continuousOn hvc
  obtain ⟨b, hb⟩ := p1ng1_exists_ht (p1ng1_ht_lt_one (p1ttU_ne
    (Complex.exp (2 * Real.pi * (v x₀).1) * (1 + (v x₀).2))))
  obtain ⟨b', hb'⟩ := p1ng1_exists_ht (p1ng1_ht_lt_one (q := pt 0) (fun h =>
    absurd (pt_injective h) (by decide)))
  have hFc : ContinuousOn F V := (hF 0).isSc0.continuousOn_base
  have hsnd : ContinuousOn (fun q : ((ScBanach.const ℂ).prod EU) 0 => d₀ q.2) V :=
    hd₀c.comp continuous_snd.continuousOn fun q hq => (hV q hq).1
  set R : ℝ := glSmall (2 * (b + 1)) with hR
  set R' : ℝ := glSmall (2 * (b' + 1)) with hR'
  set V' : Set (((ScBanach.const ℂ).prod EU) 0) :=
    ((V ∩ (fun q => p1nsHt (d₀ q.2)) ⁻¹' Iio (p1nsHt (p1ng1Pt b 0))) ∩
      (V ∩ (fun q => ‖(F q).1‖) ⁻¹' Iio R')) ∩ {q | ‖q.1‖ < R} with hV'
  have hV'o : IsOpen V' := by
    refine IsOpen.inter (IsOpen.inter ?_ ?_) (isOpen_lt (continuous_norm.comp continuous_fst)
      continuous_const)
    · exact (contMDiff_p1nsHt.continuous.comp_continuousOn hsnd).isOpen_inter_preimage hVo
        isOpen_Iio
    · exact ((continuous_norm.comp continuous_fst).comp_continuousOn hFc).isOpen_inter_preimage
        hVo isOpen_Iio
  have h0V' : (((0 : ℂ), x₀) : ((ScBanach.const ℂ).prod EU) 0) ∈ V' := by
    refine ⟨⟨⟨h0V, hb⟩, h0V, ?_⟩, ?_⟩
    · change ‖(F ((0 : ℂ), x₀)).1‖ < R'
      rw [hF0, norm_zero]; exact glSmall_pos _
    · change ‖(0 : ℂ)‖ < R
      rw [norm_zero]; exact glSmall_pos _
  have hsub : V' ⊆ V := fun q hq => hq.1.1.1
  have hV'd : IsScDomain (E := (ScBanach.const ℂ).prod EU) V' := p1nsi_isScDomain hV'o
  refine ⟨M, Vw, N, V', F, ?_⟩
  exact
    { coef := HC
      isOpen := hV'o
      mem := h0V'
      smooth := hF.of_subset hV'd hsub
      base := hF0
      par_smooth := hPs.of_subset hV'd hsub
      neck := ⟨ε, h₁, Hy, fun q hq => hdom q (hsub hq)⟩
      fst := fun q hq => (hV q (hsub hq)).2.2.2.1
      fst_lt := fun q hq => (hV q (hsub hq)).2.1
      snd_mem := fun q hq => (hV q (hsub hq)).2.2.1
      proj := fun q hq => (hV q (hsub hq)).2.2.2.2.2.2.1
      small := fun q hq => hNs _ (hV q (hsub hq)).2.2.2.2.1
      zero_iff := fun q hq => (hV q (hsub hq)).2.2.2.2.2.2.2.2.1
      par_eq := fun q hq => (hV q (hsub hq)).2.2.2.2.2.2.2.1
      eta_zero := fun q hq => by
        refine p1tt_eta_zero_of ?_
        have hx := (hV q (hsub hq)).1
        have hD0 : p1ttD (p1ttPar (p1ttA l l') v q) (pt 0) = d₀ q.2 := p1ttD_pt0 _
        have hval : p1ng1Tg c c' (p1NPre p1NLoc (ηe q.2) (Sum.inl (d₀ q.2))) = pt 0 :=
          hgpt _ 0 (by rw [← hD0]; exact (hvp q.2 hx _).1)
        by_cases ha : q.1 = 0
        · have h := ((hV q (hsub hq)).2.2.2.2.2.2.2.2.2.1 ha (pt 0)).1
          rw [show p1Mob (p1ttCf (fun _ => 0) p1ttK2 p1ttDp (p1ttPar (p1ttA l l') v q)) (pt 0) =
            d₀ q.2 from hD0, hval] at h
          exact h
        · have ha' : (F q).1 ≠ 0 := fun h => ha ((hV q (hsub hq)).2.2.2.2.2.2.2.2.1.2 h)
          have h := (hV q (hsub hq)).2.2.2.2.2.2.2.2.2.2 ha (pt 0)
          have h1 : 2 * (b + 1) < glLength q.1 := lt_glLength ha hq.2
          have h2 : 2 * (b' + 1) < glLength (F q).1 := lt_glLength ha' hq.1.2.2
          rw [show p1Mob (p1ttCf (fun _ => 0) p1ttK2 p1ttDp (p1ttPar (p1ttA l l') v q)) (pt 0) =
            d₀ q.2 from hD0, p1ng1_gl_low hβ _ (b := b) (by linarith) hq.1.1.2,
            p1ng1_gl_low hβ _ (b := b') (by linarith) hb', hval] at h
          exact h
      rel_zero_main := fun q hq h0 y => ((hV q (hsub hq)).2.2.2.2.2.2.2.2.2.1 h0 y).1
      rel_zero_ghost := fun q hq h0 y => ((hV q (hsub hq)).2.2.2.2.2.2.2.2.2.1 h0 y).2
      rel_ne := fun q hq h0 y => (hV q (hsub hq)).2.2.2.2.2.2.2.2.2.2 h0 y
      conj := fun q hq hq0 y => by
        have hF1 := (hV q (hsub hq)).2.2.2.1
        have ha' : (p1ttPar (p1ttA l l') v q).1 ≠ 0 := fun e =>
          hq0 ((hV q (hsub hq)).2.2.2.2.2.2.2.2.1.2 (hF1.trans e))
        have h2 := (hV q (hsub hq)).2.2.2.2.2.2.2.1
        rw [hF1] at h2
        rw [hF1]
        exact p1tt_conj (dp := p1ttDp) (dm := p1ttDm l l') (p1tt_mem_La' _) ha' hq0 h2 y }

include hW hδ hs1 hδ0 in
/-- **The lift between two charts at `D₁₂₃`**: `r₁` is independent of the centres and `r₂ ≤ r₁`
depends on `c'` only. -/
theorem p1tt_lift : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ c' : p1Conf3, ∃ r₂ : ℝ, 0 < r₂ ∧ r₂ ≤ r₁ ∧
    ∀ (l l' : ℂ) (_ : l ≠ 0) (_ : Real.exp (-2 * Real.pi) < ‖l'‖) (c : p1Conf3) (x₀ x₀' : EU 0)
      (e : p1Conf3), ‖x₀‖ < r₁ → ‖x₀'‖ < r₂ → P1ttRel0 hA hD l l' c c' x₀ x₀' e →
      ηe x₀' (Sum.inl (pt 0)) = 0 →
      ∀ N₂ : Set (EU 0), IsOpen N₂ → x₀' ∈ N₂ →
      ∃ (v : EU 0 → ℂ × ℂ) (M : ℝ) (Vw : Set (ℂ × ℂ)) (N : Set (ℂ × ℂ × ℂ))
        (V : Set (((ScBanach.const ℂ).prod EU) 0))
        (F : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0),
        P1ttLift hA hD hGC hσD hβ l l' c c' N₂ x₀ x₀' v M Vw N V F ∧
          ∀ a y, p1ttD (a, v x₀) y = p1Mob e y := by
  obtain ⟨r₁, hr₁, hneck⟩ := p1ng1_exists_neck hA δ h0 hmono hD fun j => (hs1 j).ge
  refine ⟨r₁, hr₁, fun c' => ?_⟩
  obtain ⟨r, hr, z, κ, hκ, hnd⟩ := p1tt_nondeg_pt hA δ h0 hmono hD 0
    (p1tt_pt0_not_mem_N hGC hs1) c'
  obtain ⟨r', hr', z', κ', hκ', hnd'⟩ := p1tt_nondeg_pt hA δ h0 hmono hD 1
    (p1nl_pt1_not_mem_N hGC hs1) c'
  refine ⟨min (min r r') r₁, lt_min (lt_min hr hr') hr₁, min_le_right _ _,
    fun l l' hl hl' c x₀ x₀' e hx₀ hx₀' hrel hη N₂ hN₂ hxN₂ => ?_⟩
  have h2 := hx₀'.trans_le (min_le_left _ _)
  have ht0 : p1nnU0 c' x₀' (Sum.inl (pt 0)) = p1Pt c' 0 := by
    change p1Mob c' (p1NLoc.ex ⟨pt 0, (ηe x₀' (Sum.inl (pt 0)) : E2)⟩) = _
    rw [hη]
    exact (congrArg (p1Mob c') (p1NLoc.ex_zero (pt 0))).trans (p1Mob_eval c' 0)
  obtain ⟨Ux, v, hUo, hxU, hvc, hvs, hve, hvp⟩ := p1tt_moved hA δ h0 hmono hD hGC hs1 hrel.1
    hrel.2.1 ht0 (p1NMap0_eta p1NLoc hA δ h0 hmono hD c' x₀').1
    ⟨z, κ, hκ, hnd x₀' (h2.trans_le (min_le_left _ _))⟩
    ⟨z', κ', hκ', hnd' x₀' (h2.trans_le (min_le_right _ _))⟩
  obtain ⟨M, Vw, N, V, F, L⟩ := p1tt_lift_full hA hD hGC hσD hδ0 hδ hW hs1 hβ hl hl' hrel hUo hxU
    hvc hvs hve hvp (N₁ := {x | ‖x‖ < r₁}) (N₂ := {x | ‖x‖ < r₁} ∩ N₂)
    (isOpen_lt continuous_norm continuous_const)
    ((isOpen_lt continuous_norm continuous_const).inter hN₂) (fun x hx => hneck x hx)
    (fun x hx => hneck x hx.1) hx₀ ⟨hx₀'.trans_le (min_le_right _ _), hxN₂⟩
  exact ⟨v, M, Vw, N, V, F, { L with snd_mem := fun q hq => (L.snd_mem q hq).2 }, hve⟩

end Lift

end GWMemoir
