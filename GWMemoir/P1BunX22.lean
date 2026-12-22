import GWMemoir.P1BunX21

/-!
# The fibre maps along lifts with smooth coefficients, and the lifts at `D₁₂₃`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), Theorem 2.57 (pp. 57–58), Proposition 2.4 and Theorem 5.1 (pp. 135–147).

* `P1bxCf`: a map `f(a, x) = (a′, x′)` with a parameter map `P` into the coefficients, and the
  relations between the maps of the source and of the target;
* **`p1bx22_exists`**: for `x₀`, `x₀′` small, the fibre maps along such a map exist near `(0, x₀)`;
* **`p1bx22_of_ttLift`**: the lifts `GWMemoir.P1ttLift` between two charts at `D₁₂₃` are of this
  form.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

section Cf

variable (C : NTChart sphTree2 ntCentre2)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono)

set_option hygiene false in
local notation "EU" => p1NEuSc hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "ηe" => p1NEta hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "QQ" => (parDom ℂ EU) 0

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **A map with smooth coefficients near `(0, x₀)`**: `f(a, x) = (a′, x′)` on `V`, a parameter map
`P(a, x) = (a′, w)` into coefficients `κ₁, κ₂, d₊, d₋`, and the relations
`u′ = g ∘ u ∘ D`, `u′ = g ∘ u ∘ C` of the maps of the two sides, `D = M(p1ttCf)`,
`C = M(p1ttCg)`. -/
structure P1bxCf (g : HolAutS2) (w₀ : W) (bf k1 k2 dp dm PA : ℂ × W → ℂ) (M : ℝ) (Vw : Set W)
    (N₀ : Set (ℂ × W)) (x₀ : EU 0) (V : Set QQ) (f : QQ → QQ) (P : QQ → ℂ × W) : Prop where
  coef : P1ttCoef w₀ bf k1 k2 dp dm PA M Vw N₀
  isOpen : IsOpen V
  mem : ((0 : ℂ), x₀) ∈ V
  smooth : IsScSmooth (E := parDom ℂ EU) (F := parDom ℂ EU) V f
  par_smooth : IsScSmooth (E := parDom ℂ EU) (F := ScBanach.const (ℂ × W)) V P
  par_base : P ((0 : ℂ), x₀) = ((0 : ℂ), w₀)
  fst : ∀ q ∈ V, (f q).1 = (P q).1
  fst_lt : ∀ q ∈ V, ‖(f q).1‖ < 1 / 2
  zero_iff : ∀ q ∈ V, q.1 = 0 ↔ (f q).1 = 0
  par_eq : ∀ q ∈ V, sdnl_cZ q.1 =
    Complex.exp (2 * Real.pi * (dm (P q) - dp (P q))) * sdnl_cZ (f q).1
  rel_zero_main : ∀ q ∈ V, q.1 = 0 → ∀ y, p1NPre p1NLoc (ηe (f q).2) (Sum.inl y) =
    g.φ (p1NPre p1NLoc (ηe q.2) (Sum.inl (p1Mob (p1ttCf k1 k2 dp (P q)) y)))
  rel_zero_ghost : ∀ q ∈ V, q.1 = 0 → ∀ y, p1NPre p1NLoc (ηe (f q).2) (Sum.inr y) =
    g.φ (p1NPre p1NLoc (ηe q.2) (Sum.inr (p1Mob (p1ttCg k1 k2 dm (P q)) y)))
  rel_ne : ∀ q ∈ V, q.1 ≠ 0 → ∀ y, p1NGl stdCutoff (f q).1 (p1NPre p1NLoc (ηe (f q).2)) y =
    g.φ (p1NGl stdCutoff q.1 (p1NPre p1NLoc (ηe q.2)) (p1Mob (p1ttCf k1 k2 dp (P q)) y))

variable {C hA hD} {g : HolAutS2} {w₀ : W} {bf k1 k2 dp dm PA : ℂ × W → ℂ} {M : ℝ} {Vw : Set W}
  {N₀ : Set (ℂ × W)} {x₀ : EU 0} {V : Set QQ} {f : QQ → QQ} {P : QQ → ℂ × W}

/-- **The data `P1bxTr` of a map with smooth coefficients.** -/
theorem P1bxCf.exists_tr (L : P1bxCf C hA hD g w₀ bf k1 k2 dp dm PA M Vw N₀ x₀ V f P) :
    ∃ (h₁ : ℝ) (G : Set QQ) (B : Set (ℂ × W)) (N : ℕ) (Ψp Ψm : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ),
      ((0 : ℂ), x₀) ∈ G ∧ G ⊆ V ∧
      P1bxTr C hA hD G f g (p1ttLa k1 k2) (fun κ => p1bxMd (p1ttCf k1 k2 dp κ))
        (fun κ => p1bxMd (p1ttCg k1 k2 dm κ)) (fun p => p1Mob (p1ttCf k1 k2 dp p.1) p.2)
        (fun p => p1Mob (p1ttCg k1 k2 dm p.1) p.2) P (fun q => p1bx21Kn h₁ (P q)) B N h₁ Ψp Ψm := by
  obtain ⟨h₁, G, B, N, Ψp, Ψm, hG, hm, hGV, hLa, hκ, K⟩ := p1bx21_exists_neck L.coef L.isOpen
    L.par_smooth L.mem L.par_base (aS := fun q : QQ => q.1) (aT := fun q => (f q).1) L.fst L.fst_lt
    L.zero_iff L.par_eq
  have hGd : IsScDomain (parDom ℂ EU) G := (relOpen_of_isOpen hG).isScDomain
  obtain ⟨hΛ, hcf, hcg⟩ := p1tt_families L.coef.k1_smooth L.coef.k2_smooth L.coef.dp_smooth
    L.coef.dm_smooth
  have hconj : ∀ q ∈ G, q.1 ≠ 0 → ∀ w, p1Mob (p1ttCg k1 k2 dm (P q)) w =
      t4kI q.1 (p1Mob (p1ttCf k1 k2 dp (P q)) (t4kI (f q).1 w)) := fun q hq h0 w => by
    have h0' : (f q).1 ≠ 0 := fun h => h0 ((L.zero_iff q (hGV hq)).2 h)
    have hb := p1bx11_mem (K.lt_half q hq) h0
    have hb' := p1bx11_mem (K.lt_half' q hq) h0'
    have hP0 : (P q).1 ≠ 0 := by rw [← L.fst q (hGV hq)]; exact h0'
    have hc := p1tt_conj (hLa q hq) hP0 h0
      (by rw [← L.fst q (hGV hq)]; exact L.par_eq q (hGV hq)) w
    rw [← sdnl_cZ_eq hP0, ← L.fst q (hGV hq), ← sdnl_cZ_eq h0] at hc
    rw [p1bx19_I hb' w]
    refine Eq.trans ?_ (congrArg (t4kI q.1) hc.symm)
    refine Eq.trans ?_ (congrArg (t4kI q.1) (p1bx19_I hb _))
    exact (t4kI_invol hb _).symm
  exact ⟨h₁, G, B, N, Ψp, Ψm, hm, hGV,
  { isOpen := hG
    smooth := IsScSmooth.of_subset hGd hGV L.smooth
    neck := K
    κn_smooth := hκ
    κf_smooth := IsScSmooth.of_subset hGd hGV L.par_smooth
    Λ_open := hΛ
    maps := hLa
    Nd_smooth := fun κ hκ y => p1bv_cmdAt_mob (I := 𝓘(ℝ, ℂ × W).prod 𝓘(ℝ, E2))
      (f := fun p : (ℂ × W) × S2 => p1ttCf k1 k2 dp p.1)
      (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × W)) (g := p1ttCf k1 k2 dp) (f := Prod.fst) (κ, y)
        (hcf κ hκ) contMDiffAt_fst) contMDiffAt_snd
    Nc_smooth := fun κ hκ y => p1bv_cmdAt_mob (I := 𝓘(ℝ, ℂ × W).prod 𝓘(ℝ, E2))
      (f := fun p : (ℂ × W) × S2 => p1ttCg k1 k2 dm p.1)
      (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × W)) (g := p1ttCg k1 k2 dm) (f := Prod.fst) (κ, y)
        (hcg κ hκ) contMDiffAt_fst) contMDiffAt_snd
    Nd_eq := fun _ _ _ => rfl
    Nc_eq := fun _ _ _ => rfl
    holD := fun _ _ => p1bxMd_holo _
    holC := fun _ _ => p1bxMd_holo _
    relP := fun q hq z _ => by
      by_cases h0 : q.1 = 0
      · have h0' := (L.zero_iff q (hGV hq)).1 h0
        rw [p1bxMP, if_pos h0', p1bxMP, if_pos h0]
        exact L.rel_zero_main q (hGV hq) h0 z
      · have h0' : (f q).1 ≠ 0 := fun h => h0 ((L.zero_iff q (hGV hq)).2 h)
        rw [p1bxMP, if_neg h0', p1bxMP, if_neg h0]
        exact L.rel_ne q (hGV hq) h0 z
    relM := fun q hq w _ => by
      by_cases h0 : q.1 = 0
      · have h0' := (L.zero_iff q (hGV hq)).1 h0
        rw [p1bxMM, if_pos h0', p1bxMM, if_pos h0]
        exact L.rel_zero_ghost q (hGV hq) h0 w
      · have h0' : (f q).1 ≠ 0 := fun h => h0 ((L.zero_iff q (hGV hq)).2 h)
        have hb := p1bx11_mem (K.lt_half q hq) h0
        rw [p1bxMM, if_neg h0', p1bxMM, if_neg h0]
        have e : t4kI q.1 (p1bxMd (p1ttCg k1 k2 dm (P q)) w) =
            p1Mob (p1ttCf k1 k2 dp (P q)) (t4kI (f q).1 w) := by
          rw [p1bxMd_apply, hconj q hq h0 w, t4kI_invol hb]
        rw [e]
        exact L.rel_ne q (hGV hq) h0 _
    conj := hconj }⟩

end Cf

/-- **The fibre maps along maps with smooth coefficients exist** near `(0, x₀)` for `‖x₀‖`,
`‖x₀′‖ < rb`. -/
theorem p1bx22_exists (C : NTChart sphTree2 ntCentre2) (hC1 : ∀ o, C.A.s0 o = 1)
    {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
    {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
    (hδ : ∀ m, C.δ m < 2 * Real.pi) (hD : P1NDense hA C.δ C.h0 C.hmono)
    (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1) :
    ∃ rb > 0, ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
      {g : HolAutS2} {w₀ : W} {bf k1 k2 dp dm PA : ℂ × W → ℂ} {M : ℝ} {Vw : Set W}
      {N₀ : Set (ℂ × W)} {x₀ : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0}
      {V : Set ((parDom ℂ (p1NEuSc hA C.δ C.h0 C.hmono hD)) 0)}
      {f : (parDom ℂ (p1NEuSc hA C.δ C.h0 C.hmono hD)) 0 →
        (parDom ℂ (p1NEuSc hA C.δ C.h0 C.hmono hD)) 0}
      {P : (parDom ℂ (p1NEuSc hA C.δ C.h0 C.hmono hD)) 0 → ℂ × W},
      P1bxCf C hA hD g w₀ bf k1 k2 dp dm PA M Vw N₀ x₀ V f P →
      ‖x₀‖ < rb → ‖(f ((0 : ℂ), x₀)).2‖ < rb →
      ∃ (G : Set ((parDom ℂ (p1NEuSc hA C.δ C.h0 C.hmono hD)) 0))
        (T : (parDom ℂ (p1NEuSc hA C.δ C.h0 C.hmono hD)) 0 → (ntFib C) 0 →L[ℝ] (ntFib C) 0),
        IsOpen G ∧ ((0 : ℂ), x₀) ∈ G ∧ G ⊆ V ∧
        P1BvFib (V := ℂ) (W := p1NEuSc hA C.δ C.h0 C.hmono hD) (X := ntFib C) (Y := ntFib C) G T ∧
        ∀ q ∈ G, ‖q.1‖ < 1 / 2 ∧ ∀ w,
          P1bxGoal C g (p1bxMd (p1ttCf k1 k2 dp (P q))) (p1bxMd (p1ttCg k1 k2 dm (P q)))
            q.1 (f q).1 (p1NEta hA C.δ C.h0 C.hmono hD q.2)
            (p1NEta hA C.δ C.h0 C.hmono hD (f q).2) w (T q w) := by
  have hge : ∀ j, 1 ≤ A.s0 j := fun j => (hs1 j).ge
  obtain ⟨r₁, hr₁, -, Hr⟩ := p1bx6_exists_rad (As := As) hA C.δ C.h0 C.hmono hD
  obtain ⟨r₂, hr₂, Hn⟩ := p1ng1_exists_neck hA C.δ C.h0 C.hmono hD hge
  obtain ⟨b₀, hbs, hb₀, -⟩ := p1ng1_exists_bg hA C.δ C.h0 C.hmono (hs1 _) (hs1 _) hδ
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  intro W _ _ _ g w₀ bf k1 k2 dp dm PA M Vw N₀ x₀ V f P L hx hx'
  obtain ⟨h₁, G, B, N, Ψp, Ψm, hm, hGV, H⟩ := L.exists_tr
  have hrad : P1bx6Rad hA C.δ C.h0 C.hmono hD As (min r₁ r₂) := fun a ha har x hxr =>
    Hr a ha (har.trans_le (min_le_left _ _)) x (hxr.trans_le (min_le_left _ _))
  have hsm : ∀ x : (p1NEuSc hA C.δ C.h0 C.hmono hD) 0, ‖x‖ < min r₁ r₂ →
      P1bxSmN C.δ C.h0 C.hmono hA hD x := fun x hxr => by
    obtain ⟨ζ, h1, h2⟩ := Hn x (hxr.trans_le (min_le_right _ _))
    exact ⟨ζ, _, h1, h2⟩
  obtain ⟨G', T, hG', hu, hGG, hT, HT⟩ := p1bx18_exists C hC1 hAs hA hD hG hs1 H hb₀ hbs hrad hsm
    (u₀ := ((0 : ℂ), x₀)) hm rfl hx hx'
  exact ⟨G', T, hG', hu, hGG.trans hGV, hT, fun q hq => ⟨H.neck.lt_half q (hGG hq), HT q hq⟩⟩

/-! ## 2. The lifts at `D₁₂₃` -/

section TT

variable {C : NTChart sphTree2 ntCentre2}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {hD : P1NDense hA C.δ C.h0 C.hmono} {hG : GlueCharts A} {hσ : P1NSigDisc A}

/-- **The lifts between two charts at `D₁₂₃`** are maps with smooth coefficients, for
`g = M_{c'}⁻¹ ∘ M_c`. -/
theorem p1bx22_of_ttLift {l l' : ℂ} {c c' : p1Conf3} {N₂ : Set (p1NEuSc hA C.δ C.h0 C.hmono hD 0)}
    {x₀ x₀' : p1NEuSc hA C.δ C.h0 C.hmono hD 0} {v : p1NEuSc hA C.δ C.h0 C.hmono hD 0 → ℂ × ℂ}
    {M : ℝ} {Vw : Set (ℂ × ℂ)} {N : Set (ℂ × ℂ × ℂ)}
    {V : Set (((ScBanach.const ℂ).prod (p1NEuSc hA C.δ C.h0 C.hmono hD)) 0)}
    {F : ((ScBanach.const ℂ).prod (p1NEuSc hA C.δ C.h0 C.hmono hD)) 0 →
      ((ScBanach.const ℂ).prod (p1NEuSc hA C.δ C.h0 C.hmono hD)) 0}
    (L : P1ttLift hA hD hG hσ isCutoff_stdCutoff l l' c c' N₂ x₀ x₀' v M Vw N V F) :
    P1bxCf C hA hD (p1bxTg c c') (v x₀) (p1ttB l l') p1ttK1 p1ttK2 p1ttDp (p1ttDm l l')
      (p1ttA l l') M Vw N x₀ V F (p1ttPar (p1ttA l l') v) where
  coef := L.coef
  isOpen := L.isOpen
  mem := L.mem
  smooth := L.smooth
  par_smooth := L.par_smooth
  par_base := Prod.ext (L.coef.par_zero _ L.coef.N_mem rfl) rfl
  fst := L.fst
  fst_lt := fun q hq => (L.fst_lt q hq).trans_le (saA1_le_half hG)
  zero_iff := L.zero_iff
  par_eq := L.par_eq
  rel_zero_main := L.rel_zero_main
  rel_zero_ghost := L.rel_zero_ghost
  rel_ne := L.rel_ne

end TT

end GWMemoir
