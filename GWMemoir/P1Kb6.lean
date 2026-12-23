import GWMemoir.P1Kb5

/-!
# The data of the fibre maps from maps with smooth coefficients, and the lift at a triple point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 (pp. 57–58),
Lemma 3.15 (p. 73) and Proposition 3.39.

* **`p1kb6_exists_tr`**: maps `s ↦ (a(s), x(s))`, `s ↦ (a'(s), X(s))` into the parameters of two
  nodal charts, related by the domain maps `M(p1ttCf)`, `M(p1ttCg)` of smooth coefficients at `P(s)`
  and by the twists of the two charts, give the data `P1hnTr` of the fibre maps near a point over
  `a = 0`, with the discs `P1kaDisc`;
* `P1huLift.mono`, **`p1kb6_coef`**: the lift between two charts at twisted triple points, with its
  coefficients `P1ttCoef` and the equation of the gluing parameters, on a smaller set.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Neck.Trans257 GWMemoir.Comp51

noncomputable section

namespace GWMemoir

/-! ## 1. The data of the fibre maps -/

section Tr

variable (C : NTChart sphTree2 ntCentre2)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono)
  {Bt : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck Bt)
  (hDB : P1NDense hB C.δ C.h0 C.hmono)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

set_option hygiene false in
local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "EB" => p1NEuSc hB C.δ C.h0 C.hmono hDB
set_option hygiene false in
local notation "ηA" => p1NEta hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "ηB" => p1NEta hB C.δ C.h0 C.hmono hDB
set_option hygiene false in
local notation "SS" => (parDom V W) 0

variable (T T' : P1hdTw twoSpheres) {a : SS → ℂ} {x : SS → EA 0} {s₀ : SS} {V₁ : Set SS}
  {P : SS → ℂ × Y} {X : SS → EB 0} {w₀ : Y} {bf k1 k2 dp dm PA : ℂ × Y → ℂ} {M : ℝ} {Vw : Set Y}
  {N₀ : Set (ℂ × Y)}

/-- **The relations of the two families of maps** at a parameter `s`, for the domain maps `M_e`,
`M_f`. -/
structure P1kbRel (e f : p1Conf3) (a a' : ℂ) (x : EA 0) (x' : EB 0) : Prop where
  zero_main : a = 0 → ∀ y, p1hfMap0 T' (ηB x') (Sum.inl y) = p1hfMap0 T (ηA x) (Sum.inl (p1Mob e y))
  zero_ghost : a = 0 → ∀ y, p1hfMap0 T' (ηB x') (Sum.inr y) =
    p1hfMap0 T (ηA x) (Sum.inr (p1Mob f y))
  ne : a ≠ 0 → ∀ y, p1hfGl T' stdCutoff a' (p1NPre p1NLoc (ηB x')) y =
    p1hfGl T stdCutoff a (p1NPre p1NLoc (ηA x)) (p1Mob e y)
  conj : a ≠ 0 → ∀ y, p1Mob e (p1ng1Inv (nodeSa_c a') y) = p1ng1Inv (nodeSa_c a) (p1Mob f y)

variable {T T'}

/-- The neck data and the discs of the twists near a point over `a = 0`. -/
lemma p1kb6_neck (HC : P1ttCoef w₀ bf k1 k2 dp dm PA M Vw N₀) (hV : IsOpen V₁) (hs₀ : s₀ ∈ V₁)
    (hPs : IsScSmooth (E := parDom V W) (F := ScBanach.const (ℂ × Y)) V₁ P)
    (hP₀ : P s₀ = ((0 : ℂ), w₀))
    (has : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) V₁ a)
    (hlt : ∀ s ∈ V₁, ‖(P s).1‖ < 1 / 2) (hz : ∀ s ∈ V₁, a s = 0 ↔ (P s).1 = 0)
    (hcb : ∀ s ∈ V₁, sdnl_cZ (a s) =
      Complex.exp (2 * Real.pi * (dm (P s) - dp (P s))) * sdnl_cZ (P s).1) :
    ∃ (g : HolAutS2) (Λg : Set (ℂ × Y)) (h₁ : ℝ) (G : Set SS) (B : Set (ℂ × Y)) (N : ℕ)
      (Ψp Ψm : (ℂ × Y) × (ℝ × ℝ) → ℝ × ℝ), IsOpen G ∧ s₀ ∈ G ∧ G ⊆ V₁ ∧
      (∀ s ∈ G, P s ∈ p1ttLa k1 k2) ∧
      IsScSmooth (E := parDom V W) (F := ScBanach.const (ℂ × Y)) G (fun s => p1bx21Kn h₁ (P s)) ∧
      P1bxNeck G (fun s => p1bx21Kn h₁ (P s)) a (fun s => (P s).1)
        (fun s => p1bxMd (p1ttCf k1 k2 dp (P s))) (fun s => p1bxMd (p1ttCg k1 k2 dm (P s)))
        B N h₁ Ψp Ψm ∧
      P1hnNear g (fun κ => p1hn10Gm T T' (p1ttCf k1 k2 dp κ))
        (fun κ => p1hn10Gg T T' (p1ttCg k1 k2 dm κ)) Λg ∧ (∀ s ∈ G, P s ∈ Λg) ∧
      ∀ s ∈ G, a s ≠ 0 → P1kaDisc T T' (p1ttCf k1 k2 dp (P s)) (p1ttCg k1 k2 dm (P s))
        (a s) (P s).1 := by
  obtain ⟨hLo, hcf, hcg⟩ := p1tt_families HC.k1_smooth HC.k2_smooth HC.dp_smooth HC.dm_smooth
  obtain ⟨h₁, G₀, B, N, Ψp, Ψm, hG₀, hm, hGV, hLa, hκ, K⟩ := p1bx21_exists_neck HC hV hPs hs₀ hP₀
    (aS := a) (aT := fun s => (P s).1) (fun _ _ => rfl) hlt hz hcb
  have hP0 : (P s₀).1 = 0 := by rw [hP₀]
  have ha0 : a s₀ = 0 := (hz s₀ hs₀).2 hP0
  have hκ₀ := hLa s₀ hm
  have f2 : p1Mob (p1ttCf k1 k2 dp (P s₀)) (pt 2) = pt 2 := p1tt_cf_zero_at hP0
  have g2 : p1Mob (p1ttCg k1 k2 dm (P s₀)) (pt 2) = pt 2 := by
    rw [p1tc1_cg_eq]; exact p1tt_cf_zero_at hP0
  obtain ⟨g, Λg, hΛg, hs₀g, hnear⟩ := p1ka2_near T T' hLo hcf hcg hκ₀ f2 g2
  obtain ⟨ρ, hT⟩ := p1hf_exists_flat T
  obtain ⟨ρ', hT'⟩ := p1hf_exists_flat T'
  obtain ⟨N₁, hN₁, n₁, r₁, hr₁, H₁⟩ := p1he_exists_radius (hcf _ hκ₀) f2 hT.pos
  obtain ⟨N₃, hN₃, n₃, r₂, hr₂, H₂⟩ := p1he_exists_radius (hcg _ hκ₀) g2 hT.pos
  obtain ⟨e₁, he₁, E₁⟩ := p1he_exists_thin hT.pos
  obtain ⟨e₂, he₂, E₂⟩ := p1he_exists_thin (lt_min hT'.pos (lt_min hr₁ hr₂))
  have hPc : ContinuousOn P G₀ := (hPs 0).continuousOn_base.mono hGV
  have hac : ContinuousOn (fun s => ‖a s‖) G₀ := ((has 0).continuousOn_base.mono hGV).norm
  set O' : Set (ℂ × Y) := Λg ∩ ((N₁ ∩ N₃) ∩ {κ | ‖κ.1‖ < e₂}) with hO'
  have hO'o : IsOpen O' := hnear.isOpen.inter ((hN₁.inter hN₃).inter
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const))
  set G : Set SS := (G₀ ∩ P ⁻¹' O') ∩ (G₀ ∩ (fun s => ‖a s‖) ⁻¹' Iio e₁) with hG
  have hGo : IsOpen G := (hPc.isOpen_inter_preimage hG₀ hO'o).inter
    (hac.isOpen_inter_preimage hG₀ isOpen_Iio)
  have hGG : G ⊆ G₀ := fun s hs => hs.1.1
  have hGd : IsScDomain (parDom V W) G := (relOpen_of_isOpen hGo).isScDomain
  refine ⟨g, Λg, h₁, G, B, N, Ψp, Ψm, hGo, ⟨⟨hm, hs₀g, ⟨n₁, n₃⟩, ?_⟩, hm, ?_⟩, hGG.trans hGV,
    fun s hs => hLa s (hGG hs), hκ.of_subset hGd hGG, K.mono hGG, hnear, fun s hs => hs.1.2.1,
    fun s hs h => ?_⟩
  · change ‖(P s₀).1‖ < e₂; rw [hP0, norm_zero]; exact he₂
  · change ‖a s₀‖ < e₁; rw [ha0, norm_zero]; exact he₁
  · have t1 := E₁ _ h hs.2.2
    have t2 := E₂ _ (fun e => h ((hz s (hGV (hGG hs))).2 e)) hs.1.2.2.2
    exact ⟨ρ, ρ', min r₁ r₂, hT, hT', t1, t2.trans (min_le_left _ _), t2.trans (min_le_right _ _),
      fun y hy hr => H₁ _ hs.1.2.2.1.1 y hy (hr.trans (min_le_left _ _)),
      fun y hy hr => H₂ _ hs.1.2.2.1.2 y hy (hr.trans (min_le_right _ _))⟩

lemma p1kb6_ap {c c' : p1Conf3} {v w : S2} (h : p1Mob c' v = p1Mob c w) :
    v = (p1hnAut c c').φ w := by rw [p1hnAut_φ, ← h, p1MobInv_p1Mob]

/-- The relation on the first sphere. -/
lemma p1kb6_relP {e f : p1Conf3} {a a' : ℂ} {x : EA 0} {x' : EB 0}
    (H : P1kbRel C hA hD hB hDB T T' e f a a' x x') (hz : a = 0 ↔ a' = 0) (hl' : ‖a'‖ < 1 / 2)
    (hd : a ≠ 0 → P1kaDisc T T' e f a a') (z : S2) : p1bxMP a' (ηB x') z =
      (p1hnGP a' (p1hn10Gm T T' e) (p1hn10Gg T T' f) z).φ (p1bxMP a (ηA x) (p1Mob e z)) := by
  by_cases h0 : a = 0
  · rw [p1bxMP, if_pos (hz.1 h0), p1bxMP, if_pos h0, p1hnGP_far (Or.inl (hz.1 h0))]
    exact p1kb6_ap (H.zero_main h0 z)
  · have h0' : a' ≠ 0 := fun h => h0 (hz.2 h)
    obtain ⟨ρ, ρ', r, d1, d2, d3, d4, d5, d6, d7⟩ := hd h0
    have k := p1hn10_GP d1 d2 h0' hl' d3 d4 d5 d6 d7 (H.conj h0) z
    rw [p1bxMP, if_neg h0', p1bxMP, if_neg h0]
    refine Eq.trans ?_ (congrArg (fun G : HolAutS2 => G.φ _) k.symm)
    exact p1kb6_ap (H.ne h0 z)

/-- The domain maps correspond under the inversions. -/
lemma p1kb6_conj {e f : p1Conf3} {a a' : ℂ} {x : EA 0} {x' : EB 0}
    (H : P1kbRel C hA hD hB hDB T T' e f a a' x x') (hb : a ∈ t4kΛ) (hb' : a' ∈ t4kΛ) (y : S2) :
    p1Mob f y = t4kI a (p1Mob e (t4kI a' y)) := by
  have e1 : ∀ {b : ℂ}, b ∈ t4kΛ → ∀ y, p1ng1Inv (nodeSa_c b) y = t4kI b y := fun {b} hb y => by
    rw [p1bx19_I hb y, sdnl_cZ_eq hb.1]
  have h2 := H.conj hb.1 y
  rw [e1 hb', e1 hb] at h2
  rw [h2, t4kI_invol hb]

/-- The relation on the second sphere. -/
lemma p1kb6_relM {e f : p1Conf3} {a a' : ℂ} {x : EA 0} {x' : EB 0}
    (H : P1kbRel C hA hD hB hDB T T' e f a a' x x') (hz : a = 0 ↔ a' = 0) (hl : ‖a‖ < 1 / 2)
    (hl' : ‖a'‖ < 1 / 2) (hd : a ≠ 0 → P1kaDisc T T' e f a a') (w : S2) : p1bxMM a' (ηB x') w =
      (p1hnGM a' (p1hn10Gm T T' e) (p1hn10Gg T T' f) w).φ (p1bxMM a (ηA x) (p1Mob f w)) := by
  by_cases h0 : a = 0
  · rw [p1bxMM, if_pos (hz.1 h0), p1bxMM, if_pos h0, p1hnGM_far hl' (Or.inl (hz.1 h0))]
    exact p1kb6_ap (H.zero_ghost h0 w)
  · have h0' : a' ≠ 0 := fun h => h0 (hz.2 h)
    have hb := p1bx11_mem hl h0
    have hb' := p1bx11_mem hl' h0'
    have h := p1kb6_relP C hA hD hB hDB H hz hl' hd (t4kI a' w)
    rw [p1bxMP, if_neg h0', p1bxMP, if_neg h0] at h
    rw [p1bxMM, if_neg h0', p1bxMM, if_neg h0, p1hnGM_ne h0', p1kb6_conj C hA hD hB hDB H hb hb' w,
      t4kI_invol hb]
    exact h

set_option maxHeartbeats 1000000 in
-- the neck data, the target maps and the relations are combined
/-- **The data of the fibre maps** near a point over `a = 0`. -/
theorem p1kb6_exists_tr (HC : P1ttCoef w₀ bf k1 k2 dp dm PA M Vw N₀) (hV : IsOpen V₁)
    (hs₀ : s₀ ∈ V₁) (hPs : IsScSmooth (E := parDom V W) (F := ScBanach.const (ℂ × Y)) V₁ P)
    (hP₀ : P s₀ = ((0 : ℂ), w₀))
    (has : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) V₁ a)
    (hxs : IsScSmooth (E := parDom V W) (F := EA) V₁ x)
    (hXs : IsScSmooth (E := parDom V W) (F := EB) V₁ X)
    (hlt : ∀ s ∈ V₁, ‖(P s).1‖ < 1 / 2) (hz : ∀ s ∈ V₁, a s = 0 ↔ (P s).1 = 0)
    (hcb : ∀ s ∈ V₁, sdnl_cZ (a s) =
      Complex.exp (2 * Real.pi * (dm (P s) - dp (P s))) * sdnl_cZ (P s).1)
    (HR : ∀ s ∈ V₁, P1kbRel C hA hD hB hDB T T' (p1ttCf k1 k2 dp (P s)) (p1ttCg k1 k2 dm (P s))
      (a s) (P s).1 (x s) (X s)) :
    ∃ (g : HolAutS2) (Λg : Set (ℂ × Y)) (h₁ : ℝ) (G : Set SS) (B : Set (ℂ × Y)) (N : ℕ)
      (Ψp Ψm : (ℂ × Y) × (ℝ × ℝ) → ℝ × ℝ), s₀ ∈ G ∧ G ⊆ V₁ ∧
      P1hnTr C hA hD hB hDB G a (fun s => (P s).1) x X g
        (fun κ => p1hn10Gm T T' (p1ttCf k1 k2 dp κ)) (fun κ => p1hn10Gg T T' (p1ttCg k1 k2 dm κ))
        Λg P (p1ttLa k1 k2)
        (fun κ => p1bxMd (p1ttCf k1 k2 dp κ)) (fun κ => p1bxMd (p1ttCg k1 k2 dm κ))
        (fun p => p1Mob (p1ttCf k1 k2 dp p.1) p.2) (fun p => p1Mob (p1ttCg k1 k2 dm p.1) p.2) P
        (fun s => p1bx21Kn h₁ (P s)) B N h₁ Ψp Ψm ∧
      ∀ s ∈ G, a s ≠ 0 → P1kaDisc T T' (p1ttCf k1 k2 dp (P s)) (p1ttCg k1 k2 dm (P s))
        (a s) (P s).1 := by
  obtain ⟨hLo, hcf, hcg⟩ := p1tt_families HC.k1_smooth HC.k2_smooth HC.dp_smooth HC.dm_smooth
  obtain ⟨g, Λg, h₁, G, B, N, Ψp, Ψm, hGo, hm, hGV, hLa, hκ, K, hnear, hΛ, hdisc⟩ :=
    p1kb6_neck (T := T) (T' := T') HC hV hs₀ hPs hP₀ has hlt hz hcb
  have hGd : IsScDomain (parDom V W) G := (relOpen_of_isOpen hGo).isScDomain
  refine ⟨g, Λg, h₁, G, B, N, Ψp, Ψm, hm, hGV, ?_, hdisc⟩
  exact
  { isOpen := hGo
    a_smooth := has.of_subset hGd hGV
    a'_smooth := p1cc_sm_comp (f := fun v : ℂ × Y => v.1) contDiff_fst hGo (hPs.of_subset hGd hGV)
    smooth := hxs.of_subset hGd hGV
    smooth' := hXs.of_subset hGd hGV
    neck := K
    κn_smooth := hκ
    κf_smooth := hPs.of_subset hGd hGV
    Λ_open := hLo
    maps := hLa
    Nd_smooth := fun κ hκ y => p1bv_cmdAt_mob (I := 𝓘(ℝ, ℂ × Y).prod 𝓘(ℝ, E2))
      (f := fun p : (ℂ × Y) × S2 => p1ttCf k1 k2 dp p.1)
      (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × Y)) (g := p1ttCf k1 k2 dp) (f := Prod.fst) (κ, y)
        (hcf κ hκ) contMDiffAt_fst) contMDiffAt_snd
    Nc_smooth := fun κ hκ y => p1bv_cmdAt_mob (I := 𝓘(ℝ, ℂ × Y).prod 𝓘(ℝ, E2))
      (f := fun p : (ℂ × Y) × S2 => p1ttCg k1 k2 dm p.1)
      (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × Y)) (g := p1ttCg k1 k2 dm) (f := Prod.fst) (κ, y)
        (hcg κ hκ) contMDiffAt_fst) contMDiffAt_snd
    Nd_eq := fun _ _ _ => rfl
    Nc_eq := fun _ _ _ => rfl
    holD := fun _ _ => p1bxMd_holo _
    holC := fun _ _ => p1bxMd_holo _
    target := hnear
    lf_smooth := hPs.of_subset hGd hGV
    lf_maps := hΛ
    relP := fun s hs z _ => p1kb6_relP C hA hD hB hDB (HR s (hGV hs)) (hz s (hGV hs))
      (hlt s (hGV hs)) (hdisc s hs) z
    relM := fun s hs w _ => p1kb6_relM C hA hD hB hDB (HR s (hGV hs)) (hz s (hGV hs))
      (K.lt_half s hs) (hlt s (hGV hs)) (hdisc s hs) w
    conj := fun s hs h0 w => p1kb6_conj C hA hD hB hDB (HR s (hGV hs))
      (p1bx11_mem (K.lt_half s hs) h0) (p1bx11_mem (hlt s (hGV hs))
        fun h => h0 ((hz s (hGV hs)).2 h)) w }

end Tr

/-! ## 2. The lift at a triple point with its coefficients -/

section Lift

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {β : ℝ → ℝ} {hβ : IsCutoff β}

set_option hygiene false in
local notation "EU" => p1NEuSc hA δ h0 hmono hD

variable {l l' : ℂ} {T T' : P1hdTw twoSpheres} {N₂ : Set (EU 0)} {x₀ x₀' : EU 0} {v : EU 0 → ℂ × ℂ}
  {V : Set (((ScBanach.const ℂ).prod EU) 0)}
  {F : ((ScBanach.const ℂ).prod EU) 0 → ((ScBanach.const ℂ).prod EU) 0}

/-- A lift on a smaller open set. -/
theorem P1huLift.mono (L : P1huLift hA hD hG hσ β hβ l l' T T' N₂ x₀ x₀' v V F)
    {V' : Set (((ScBanach.const ℂ).prod EU) 0)} (hV' : IsOpen V') (hm : ((0 : ℂ), x₀) ∈ V')
    (hs : V' ⊆ V) : P1huLift hA hD hG hσ β hβ l l' T T' N₂ x₀ x₀' v V' F where
  isOpen := hV'
  mem := hm
  smooth := L.smooth.of_subset (p1nsi_isScDomain hV') hs
  base := L.base
  par_smooth := L.par_smooth.of_subset (p1nsi_isScDomain hV') hs
  fst q hq := L.fst q (hs hq)
  fst_lt q hq := L.fst_lt q (hs hq)
  snd_mem q hq := L.snd_mem q (hs hq)
  proj q hq := L.proj q (hs hq)
  small q hq := L.small q (hs hq)
  zero_iff q hq := L.zero_iff q (hs hq)
  eta_zero q hq := L.eta_zero q (hs hq)
  rel_zero_main q hq := L.rel_zero_main q (hs hq)
  rel_zero_ghost q hq := L.rel_zero_ghost q (hs hq)
  rel_ne q hq := L.rel_ne q (hs hq)
  conj q hq := L.conj q (hs hq)

/-- **The coefficients of a lift**, on a smaller open set. -/
theorem p1kb6_coef (hl : l ≠ 0) (hl' : Real.exp (-2 * Real.pi) < ‖l'‖)
    (L : P1huLift hA hD hG hσ β hβ l l' T T' N₂ x₀ x₀' v V F) :
    ∃ (V' : Set (((ScBanach.const ℂ).prod EU) 0)) (M : ℝ) (Vw : Set (ℂ × ℂ))
      (N : Set (ℂ × ℂ × ℂ)), P1huLift hA hD hG hσ β hβ l l' T T' N₂ x₀ x₀' v V' F ∧
      P1ttCoef (v x₀) (p1ttB l l') p1ttK1 p1ttK2 p1ttDp (p1ttDm l l') (p1ttA l l') M Vw N ∧
      p1ttPar (p1ttA l l') v (((0 : ℂ), x₀) : ((ScBanach.const ℂ).prod EU) 0) = ((0 : ℂ), v x₀) ∧
      ∀ q ∈ V', sdnl_cZ q.1 = Complex.exp (2 * Real.pi * (p1ttDm l l' (p1ttPar (p1ttA l l') v q) -
        p1ttDp (p1ttPar (p1ttA l l') v q))) * sdnl_cZ (p1ttPar (p1ttA l l') v q).1 := by
  obtain ⟨M, Vw, N, HC, -⟩ := p1tt_coef hl hl' (v x₀)
  obtain ⟨ε, hε, H⟩ := HC.hyp _ le_rfl
  have hPc : ContinuousOn (p1ttPar (p1ttA l l') v) V := (L.par_smooth 0).continuousOn_base
  have hvc : ContinuousOn (fun q : ((ScBanach.const ℂ).prod EU) 0 => (q.1, v q.2)) V :=
    continuous_fst.continuousOn.prodMk (continuous_snd.comp_continuousOn hPc)
  have hP₀ : p1ttPar (p1ttA l l') v (((0 : ℂ), x₀) : ((ScBanach.const ℂ).prod EU) 0) =
      ((0 : ℂ), v x₀) := Prod.ext (HC.par_zero _ HC.N_mem rfl) rfl
  have hdo : IsOpen (tr257_dom ε Vw) :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (H.isOpen_V.preimage continuous_snd)
  refine ⟨(V ∩ (fun q : ((ScBanach.const ℂ).prod EU) 0 => (q.1, v q.2)) ⁻¹' N) ∩
    (V ∩ p1ttPar (p1ttA l l') v ⁻¹' tr257_dom ε Vw), M, Vw, N, L.mono
      ((hvc.isOpen_inter_preimage L.isOpen HC.N_open).inter
        (hPc.isOpen_inter_preimage L.isOpen hdo)) ⟨⟨L.mem, HC.N_mem⟩, L.mem, ?_⟩
      fun q hq => hq.1.1, HC, hP₀, fun q hq => ?_⟩
  · change p1ttPar (p1ttA l l') v _ ∈ tr257_dom ε Vw
    rw [hP₀]
    exact ⟨by rw [norm_zero]; exact hε, HC.mem⟩
  · have h1 := H.cb _ hq.2.2
    rw [show p1ttB l l' (p1ttPar (p1ttA l l') v q) = q.1 from HC.par_b _ hq.1.2] at h1
    exact h1

end Lift

end GWMemoir
