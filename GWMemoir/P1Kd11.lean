import GWMemoir.P1Kd10
import GWMemoir.P1BunR16
import GWMemoir.P1Hw11

/-!
# The data of the fibre maps near one node of a chart on the chain

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), Theorem 2.57 (pp. 57–58) and Lemma 3.15 (p. 73).

Source and target are families of twisted maps near one node, `y ↦ M_{T(l(s))(y)}(W_s(y))` and
`y ↦ M_{T'(k(s))(y)}(W'_s(y))`, related by the domain maps with the parameters `P(s)`.

* `P1kdLf`: a lift between two such families, with its parameters;
* `p1kd11_relP`, `p1kd11_conj`: the relation of the maps without the twists;
* **`p1kd11_exists_rtr`**: a lift gives the data `P1hnRTr` near a point over `a = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory
open GWMemoir.Neck.Trans257

noncomputable section

namespace GWMemoir

/-! ## 1. The relation without the twists -/

section Rel

variable {T T' : P1hdTw twoSpheres} {W W' : twoSpheres.S → S2} {a a' : ℂ} {f e c : p1Conf3}

/-- The relation on the first sphere. -/
lemma p1kd11_relP (H : P1hwRel T T' W W' a a' f e c) (hl' : ‖a'‖ < 1 / 2)
    (hd : a ≠ 0 → P1kaDisc T T' e c a a') (z : S2) : p1bucPm a' W' z =
      (p1hnGP a' (p1hn10Gm T T' e) (p1hn10Gg T T' c) z).φ (p1bucPm a W (p1Mob e z)) := by
  by_cases h0 : a = 0
  · have h0' := H.zero.1 h0
    rw [p1buc6_Pm0 h0', p1buc6_Pm0 h0, p1hnGP_far (Or.inl h0')]
    exact p1kb6_ap ((H.rel_zero h0).2.2.1 z)
  · have h0' : a' ≠ 0 := fun h => h0 (H.zero.2 h)
    obtain ⟨ρ, ρ', r, d1, d2, d3, d4, d5, d6, d7⟩ := hd h0
    have k := p1hn10_GP d1 d2 h0' hl' d3 d4 d5 d6 d7 (H.rel_ne h0).2 z
    rw [p1buc6_Pm1 h0', p1buc6_Pm1 h0]
    refine Eq.trans ?_ (congrArg (fun G : HolAutS2 => G.φ _) k.symm)
    exact p1kb6_ap ((H.rel_ne h0).1 z)

/-- The domain maps correspond under the inversions. -/
lemma p1kd11_conj (H : P1hwRel T T' W W' a a' f e c) (hb : a ∈ t4kΛ) (hb' : a' ∈ t4kΛ) (y : S2) :
    p1Mob c y = t4kI a (p1Mob e (t4kI a' y)) := by
  have e1 : ∀ {b : ℂ}, b ∈ t4kΛ → ∀ y, p1ng1Inv (nodeSa_c b) y = t4kI b y := fun {b} hb y => by
    rw [p1bx19_I hb y, sdnl_cZ_eq hb.1]
  have h2 := (H.rel_ne hb.1).2 y
  rw [e1 hb', e1 hb] at h2
  rw [h2, t4kI_invol hb]

end Rel

/-! ## 2. The lifts -/

section Lf

variable {S : ScBanach} {Q R : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [FiniteDimensional ℝ Q] [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]

/-- **A lift between two families of twisted maps near one node** over the open set `U`: the gluing
parameters are `a(s)` and the first component of `P(s)`, the domain maps have the parameters
`P(s)`. -/
structure P1kdLf (T : Q → P1hdTw twoSpheres) (T' : R → P1hdTw twoSpheres) (Λ : Set Q) (Λ' : Set R)
    (U : Set (S 0)) (s₀ : S 0) (a : S 0 → ℂ) (l : S 0 → Q) (k : S 0 → R) (f : p1Conf3)
    (W W' : S 0 → twoSpheres.S → S2) (P : S 0 → ℂ × P1tcW) : Prop where
  isOpen : IsOpen U
  mem : s₀ ∈ U
  a_smooth : IsScSmooth (F := ScBanach.const ℂ) U a
  l_smooth : IsScSmooth (F := ScBanach.const Q) U l
  k_smooth : IsScSmooth (F := ScBanach.const R) U k
  P_smooth : IsScSmooth (F := ScBanach.const (ℂ × P1tcW)) U P
  l_mem : ∀ s ∈ U, l s ∈ Λ
  k_mem : ∀ s ∈ U, k s ∈ Λ'
  P_zero : (P s₀).1 = 0
  rel : ∀ s ∈ U, P1hwRel (T (l s)) (T' (k s)) (W s) (W' s) (a s) (P s).1 f
    (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s)) (p1ttCg p1tcK1 p1tcK2 p1tcDm (P s))

end Lf

/-! ## 3. The data of the fibre maps -/

section Tr

variable (C : NTChart sphTree2 ntCentre2)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono)
  {Bt : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck Bt)
  (hDB : P1NDense hB C.δ C.h0 C.hmono)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W₀ : ScBanach}
  {Q R : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]

set_option hygiene false in
local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "EB" => p1NEuSc hB C.δ C.h0 C.hmono hDB
set_option hygiene false in
local notation "ηA" => p1NEta hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "ηB" => p1NEta hB C.δ C.h0 C.hmono hDB
set_option hygiene false in
local notation "SS" => (parDom V W₀) 0

variable {T : Q → P1hdTw twoSpheres} {T' : R → P1hdTw twoSpheres} {Λ : Set Q} {Λ' : Set R}
  {ρ ρ' : ℝ} {U : Set SS} {s₀ : SS} {a : SS → ℂ} {l : SS → Q} {k : SS → R} {f : p1Conf3}
  {W W' : SS → twoSpheres.S → S2} {P : SS → ℂ × P1tcW} {x : SS → EA 0} {x' : SS → EB 0}

set_option maxHeartbeats 1600000 in
-- the neck data, the target maps and the relations are combined
/-- **The data of the fibre maps along a lift** near a point over `a = 0`, for families of
twists. -/
theorem p1kd11_exists_rtr (HT : P1hwTw T Λ ρ) (HT' : P1hwTw T' Λ' ρ')
    (L : P1kdLf (S := parDom V W₀) T T' Λ Λ' U s₀ a l k f W W' P)
    (hxs : IsScSmooth (E := parDom V W₀) (F := EA) U x)
    (hxs' : IsScSmooth (E := parDom V W₀) (F := EB) U x')
    (hl : ∀ s ∈ U, ∀ y : S2, 399 / 400 ≤ p1nsHt y →
      p1bxPre (ηA (x s)) (Sum.inl y) = W s (Sum.inl y))
    (hr : ∀ s ∈ U, ∀ y : S2, p1bxPre (ηA (x s)) (Sum.inr y) = W s (Sum.inr y))
    (hl' : ∀ s ∈ U, ∀ y : S2, 399 / 400 ≤ p1nsHt y →
      p1bxPre (ηB (x' s)) (Sum.inl y) = W' s (Sum.inl y))
    (hr' : ∀ s ∈ U, ∀ y : S2, p1bxPre (ηB (x' s)) (Sum.inr y) = W' s (Sum.inr y)) :
    ∃ (g : HolAutS2) (Λg : Set ((ℂ × P1tcW) × Q × R)) (h₁ : ℝ) (G : Set SS) (B : Set (ℂ × P1tcW))
      (N : ℕ) (Ψp Ψm : (ℂ × P1tcW) × (ℝ × ℝ) → ℝ × ℝ) (Hr : ℝ), s₀ ∈ G ∧ G ⊆ U ∧ Hr < 1 ∧
      P1hnNear g (fun q => p1hn10Gm (T q.2.1) (T' q.2.2) (p1ttCf p1tcK1 p1tcK2 p1tcDp q.1))
        (fun q => p1hn10Gg (T q.2.1) (T' q.2.2) (p1ttCg p1tcK1 p1tcK2 p1tcDm q.1)) Λg ∧
      P1hnRTr C hA hD hB hDB G a (fun s => (P s).1) x x' g
        (fun q => p1hn10Gg (T q.2.1) (T' q.2.2) (p1ttCg p1tcK1 p1tcK2 p1tcDm q.1)) Λg
        (fun s => (P s, l s, k s)) (p1ttLa p1tcK1 p1tcK2)
        p1bwtD p1bwtC (fun p => p1tcD p.1 p.2) (fun p => p1tcC p.1 p.2) P
        (fun s => p1bwtKn h₁ (P s)) B N h₁ Ψp Ψm Hr ∧
      (∀ s ∈ G, ∀ z, Hr ≤ p1nsHt z → 399 / 400 ≤ p1nsHt (p1bwtD (P s) z)) ∧
      (∀ s ∈ G, ∀ z, p1bucPm (P s).1 (W' s) z =
        (p1hnGP (P s).1 (p1hn10Gm (T (l s)) (T' (k s)) (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s)))
          (p1hn10Gg (T (l s)) (T' (k s)) (p1ttCg p1tcK1 p1tcK2 p1tcDm (P s))) z).φ
          (p1bucPm (a s) (W s) (p1bwtD (P s) z))) ∧
      (∀ s ∈ G, a s ≠ 0 → ∀ y, p1bwtC (P s) y = t4kI (a s) (p1bwtD (P s) (t4kI (P s).1 y))) ∧
      (∀ s ∈ G, a s ≠ 0 → P1kaDisc (T (l s)) (T' (k s)) (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s))
        (p1ttCg p1tcK1 p1tcK2 p1tcDm (P s)) (a s) (P s).1) := by
  obtain ⟨h₁, O, B, N, Ψp, Ψm, h1, hO, hO0, hKs, hKm, hmp, hmm, hdp, hdm, HO⟩ :=
    p1bwt_neckL (p1tc1_coef (P s₀).2)
  obtain ⟨q1, q2, q3, q4⟩ := p1tc_smooth
  obtain ⟨hLo, hcf, hcg⟩ := p1tt_families q1 q2 q3 q4
  have hPs := L.P_smooth
  have hP0 : (P s₀).1 = 0 := L.P_zero
  have hP0' : P s₀ = ((0 : ℂ), (P s₀).2) := Prod.ext hP0 rfl
  have hzU : ∀ s ∈ U, a s = 0 ↔ (P s).1 = 0 := fun s hs => (L.rel s hs).zero
  have ha0 : a s₀ = 0 := (hzU s₀ L.mem).2 hP0
  have hκ₀ : P s₀ ∈ p1ttLa p1tcK1 p1tcK2 := p1tc_mem_La_zero hP0
  have f2 : p1Mob (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s₀)) (pt 2) = pt 2 := p1tt_cf_zero_at hP0
  have g2 : p1Mob (p1ttCg p1tcK1 p1tcK2 p1tcDm (P s₀)) (pt 2) = pt 2 := by
    rw [p1tc1_cg_eq]; exact p1tt_cf_zero_at hP0
  have hl₀ := L.l_mem s₀ L.mem
  have hk₀ := L.k_mem s₀ L.mem
  obtain ⟨g, Λg, hs₀g, hnear⟩ := p1kd6_near HT HT' hLo hcf hcg hκ₀ hl₀ hk₀ f2 g2
  obtain ⟨Sg, hSg⟩ := hnear.exists_ht
  -- the discs
  have hρ := (HT.flat _ hl₀).pos
  have hρ' := (HT'.flat _ hk₀).pos
  obtain ⟨N₁, hN₁, n₁, r₁, hr₁, H₁⟩ := p1he_exists_radius (hcf _ hκ₀) f2 hρ
  obtain ⟨N₃, hN₃, n₃, r₂, hr₂, H₂⟩ := p1he_exists_radius (hcg _ hκ₀) g2 hρ
  obtain ⟨e₁, he₁, E₁⟩ := p1he_exists_thin hρ
  obtain ⟨e₂, he₂, E₂⟩ := p1he_exists_thin (lt_min hρ' (lt_min hr₁ hr₂))
  -- the heights
  have hNd : ∀ κ ∈ p1ttLa p1tcK1 p1tcK2, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ × P1tcW).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun p : (ℂ × P1tcW) × S2 => p1tcD p.1 p.2) (κ, y) := fun κ hκ y =>
    p1bv_cmdAt_mob (I := 𝓘(ℝ, ℂ × P1tcW).prod 𝓘(ℝ, E2))
      (f := fun p : (ℂ × P1tcW) × S2 => p1ttCf p1tcK1 p1tcK2 p1tcDp p.1)
      (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × P1tcW)) (g := p1ttCf p1tcK1 p1tcK2 p1tcDp)
        (f := Prod.fst) (κ, y) (hcf κ hκ) contMDiffAt_fst) contMDiffAt_snd
  obtain ⟨Hr₁, hHr₁, hev⟩ := p1brc5_high (Nf := fun p : (ℂ × P1tcW) × S2 => p1tcD p.1 p.2)
    (hNd _ hκ₀ (pt 2)).continuousAt f2 (by norm_num : (399 / 400 : ℝ) < 1)
  set Hr := max (max Hr₁ (399 / 400)) (p1nnHs (Sg + 1)) with hHr
  have hHr1 : Hr < 1 := max_lt (max_lt hHr₁ (by norm_num)) (p1nnHs_lt_one _)
  have hHr4 : 399 / 400 ≤ Hr := (le_max_right _ _).trans (le_max_left _ _)
  have hHrg : p1nnHs Sg < Hr :=
    (p1nnHs_strictMono (by linarith : Sg < Sg + 1)).trans_le (le_max_right _ _)
  obtain ⟨O₂, hO₂s, hO₂, hO₂0⟩ := _root_.mem_nhds_iff.1 hev
  obtain ⟨Sr, hSr⟩ := p1brc2_high hHr1
  obtain ⟨ε, hε, hεS⟩ := p1bx17_small_b Sr
  obtain ⟨εg, hεg, hεgS⟩ := p1bx17_small_b Sg
  have hPc : ContinuousOn P U := hPs.isSc1.isSc0.continuousOn_base
  have hac : ContinuousOn (fun s => ‖a s‖) U := L.a_smooth.isSc1.isSc0.continuousOn_base.norm
  have hlc : ContinuousOn (fun s => (P s, l s, k s)) U :=
    hPc.prodMk (L.l_smooth.isSc1.isSc0.continuousOn_base.prodMk
      L.k_smooth.isSc1.isSc0.continuousOn_base)
  -- the domain of the equation of the gluing parameters
  have hec : Continuous fun p : ℂ × P1tcW =>
      (Complex.exp (2 * Real.pi * (p1tcDm p - p1tcDp p)), p.1) :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (q4.continuous.sub q3.continuous))).prodMk continuous_fst
  set em := min (min ε εg) (min e₂ (1 / 2)) with hem
  have hem0 : 0 < em := lt_min (lt_min hε hεg) (lt_min he₂ (by norm_num))
  set O' : Set (ℂ × P1tcW) := (O ∩ (p1ttLa p1tcK1 p1tcK2 ∩ (fun p : ℂ × P1tcW =>
    (Complex.exp (2 * Real.pi * (p1tcDm p - p1tcDp p)), p.1)) ⁻¹' p1pmDom)) ∩
      ((N₁ ∩ N₃) ∩ (O₂ ∩ {κ | ‖κ.1‖ < em})) with hO'
  have hO'o : IsOpen O' := (hO.inter (hLo.inter (p1pm_isOpen_dom.preimage hec))).inter
    ((hN₁.inter hN₃).inter (hO₂.inter (isOpen_lt (continuous_norm.comp continuous_fst)
      continuous_const)))
  set G : Set SS := ((U ∩ P ⁻¹' O') ∩ (U ∩ (fun s => (P s, l s, k s)) ⁻¹' Λg)) ∩
    (U ∩ (fun s => ‖a s‖) ⁻¹' Iio e₁) with hG
  have hGo : IsOpen G := ((hPc.isOpen_inter_preimage L.isOpen hO'o).inter
    (hlc.isOpen_inter_preimage L.isOpen hnear.isOpen)).inter
      (hac.isOpen_inter_preimage L.isOpen isOpen_Iio)
  have hGd : IsScDomain (parDom V W₀) G := (relOpen_of_isOpen hGo).isScDomain
  have hGV : G ⊆ U := fun s hs => hs.2.1
  have hGO : ∀ s ∈ G, P s ∈ O := fun s hs => hs.1.1.2.1.1
  have hOd : IsScDomain (ScBanach.const (ℂ × P1tcW)) O := (relOpen_of_isOpen hO).isScDomain
  have hsm : ∀ s ∈ G, ‖(P s).1‖ < em := fun s hs => hs.1.1.2.2.2.2
  have hla' : ∀ s ∈ G, ‖(P s).1‖ < 1 / 2 := fun s hs =>
    (hsm s hs).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hcz : ∀ s ∈ G, sdnl_cZ (a s) =
      Complex.exp (2 * Real.pi * (p1tcDm (P s) - p1tcDp (P s))) * sdnl_cZ (P s).1 := fun s hs =>
    p1kd6_cz hs.1.1.2.1.2.1 (hzU s (hGV hs)) hs.1.1.2.1.2.2
      fun h => ((L.rel s (hGV hs)).rel_ne h).2
  have hab : ∀ s ∈ G, a s = p1tcB (P s) := fun s hs =>
    (HO (P s) (hGO s hs)).2.1 (a s) (hcz s hs)
  have hla : ∀ s ∈ G, ‖a s‖ < 1 / 2 := fun s hs => by
    rw [hab s hs]; exact (HO (P s) (hGO s hs)).1
  have hz : ∀ s ∈ G, (P s).1 = 0 ↔ a s = 0 := fun s hs => (hzU s (hGV hs)).symm
  have hdisc : ∀ s ∈ G, a s ≠ 0 → P1kaDisc (T (l s)) (T' (k s))
      (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s)) (p1ttCg p1tcK1 p1tcK2 p1tcDm (P s)) (a s) (P s).1 :=
    fun s hs h => by
      have t1 := E₁ _ h hs.2.2
      have t2 := E₂ _ (fun e => h ((hz s hs).1 e)) ((hsm s hs).trans_le
        ((min_le_right _ _).trans (min_le_left _ _)))
      exact ⟨ρ, ρ', min r₁ r₂, HT.flat _ (L.l_mem s (hGV hs)), HT'.flat _ (L.k_mem s (hGV hs)), t1,
        t2.trans (min_le_left _ _), t2.trans (min_le_right _ _),
        fun y hy hr => H₁ _ hs.1.1.2.2.1.1 y hy (hr.trans (min_le_left _ _)),
        fun y hy hr => H₂ _ hs.1.1.2.2.1.2 y hy (hr.trans (min_le_right _ _))⟩
  have hDh : ∀ s ∈ G, ∀ z, Hr ≤ p1nsHt z → 399 / 400 ≤ p1nsHt (p1bwtD (P s) z) := fun s hs z hz =>
    (hO₂s hs.1.1.2.2.2.1 z (((le_max_left _ _).trans (le_max_left _ _)).trans hz)).le
  have hrel : ∀ s ∈ G, ∀ z, p1bucPm (P s).1 (W' s) z =
        (p1hnGP (P s).1 (p1hn10Gm (T (l s)) (T' (k s)) (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s)))
          (p1hn10Gg (T (l s)) (T' (k s)) (p1ttCg p1tcK1 p1tcK2 p1tcDm (P s))) z).φ
          (p1bucPm (a s) (W s) (p1bwtD (P s) z)) := fun s hs z =>
    p1kd11_relP (L.rel s (hGV hs)) (hla' s hs) (hdisc s hs) z
  have hconj : ∀ s ∈ G, a s ≠ 0 → ∀ y, p1bwtC (P s) y =
      t4kI (a s) (p1bwtD (P s) (t4kI (P s).1 y)) := fun s hs h0 y =>
    p1kd11_conj (L.rel s (hGV hs)) (p1bx11_mem (hla s hs) h0)
      (p1bx11_mem (hla' s hs) fun h => h0 ((hz s hs).1 h)) y
  -- the relation in the chart at `e₂`
  have hP : ∀ s ∈ G, ∀ z, Hr ≤ p1nsHt z → p1bxMP (P s).1 (ηB (x' s)) z =
        (p1hnGP (P s).1 (p1hn10Gm (T (l s)) (T' (k s)) (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s)))
          (p1hn10Gg (T (l s)) (T' (k s)) (p1ttCg p1tcK1 p1tcK2 p1tcDm (P s))) z).φ
          (p1bxMP (a s) (ηA (x s)) (p1bwtD (P s) z)) := fun s hs z hh => by
    rw [p1buc6_MP, p1buc6_MP,
      p1buc6_mcongr (hla' s hs) (hl' s (hGV hs) z (hHr4.trans hh)) fun _ _ => hr' s (hGV hs) _,
      p1buc6_mcongr (hla s hs) (hl s (hGV hs) _ (hDh s hs z hh)) fun _ _ => hr s (hGV hs) _]
    exact hrel s hs z
  refine ⟨g, Λg, h₁, G, B, N, Ψp, Ψm, Hr, ⟨⟨⟨L.mem, ⟨⟨?_, hκ₀, ?_⟩, ⟨n₁, n₃⟩, hO₂0, ?_⟩⟩, L.mem,
    hs₀g⟩, L.mem, ?_⟩, hGV, hHr1, hnear, ?_, hDh, hrel, hconj, hdisc⟩
  · rw [hP0']; exact hO0
  · change (_, (P s₀).1) ∈ p1pmDom
    rw [hP0]
    exact (p1pm_mem_W_zero (Complex.exp_ne_zero _)).1
  · change ‖(P s₀).1‖ < em; rw [hP0, norm_zero]; exact hem0
  · change ‖a s₀‖ < e₁; rw [ha0, norm_zero]; exact he₁
  exact
  { isOpen := hGo
    a_smooth := L.a_smooth.of_subset hGd hGV
    a'_smooth := p1cc_sm_comp (f := fun v : ℂ × P1tcW => v.1) contDiff_fst hGo
      (hPs.of_subset hGd hGV)
    smooth := hxs.of_subset hGd hGV
    smooth' := hxs'.of_subset hGd hGV
    neck :=
    { one_le := h1
      maps := fun s hs => hKm (hGO s hs)
      mapP := hmp
      mapM := hmm
      dispP := hdp
      dispM := hdm
      lt_half := hla
      lt_half' := hla'
      zero_iff := hz
      len := fun s hs h => by
        rw [hab s hs]; exact (HO (P s) (hGO s hs)).2.2.1 fun h0 => h ((hz s hs).1 h0)
      main := fun s hs r t hr hc =>
        (HO (P s) (hGO s hs)).2.2.2.1 r t hr (hc.imp (hz s hs).2 id)
      ghost := fun s hs r t hr hc =>
        (HO (P s) (hGO s hs)).2.2.2.2 r t hr (hc.imp (hz s hs).2 id) }
    κn_smooth := by
      have h2 : IsScSmooth (E := ScBanach.const (ℂ × P1tcW)) (F := ScBanach.const (ℂ × P1tcW)) O
          (p1bwtKn h₁) := isScSmooth_of_contDiffOn_const_finiteDim hOd hKs
      exact IsScSmooth.comp hGd hOd h2 (hPs.of_subset hGd hGV) fun s hs => hGO s hs
    κf_smooth := hPs.of_subset hGd hGV
    Λ_open := hLo
    maps := fun s hs => hs.1.1.2.1.2.1
    Nd_smooth := hNd
    Nc_smooth := fun κ hκ y => p1bv_cmdAt_mob (I := 𝓘(ℝ, ℂ × P1tcW).prod 𝓘(ℝ, E2))
      (f := fun p : (ℂ × P1tcW) × S2 => p1ttCg p1tcK1 p1tcK2 p1tcDm p.1)
      (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × P1tcW)) (g := p1ttCg p1tcK1 p1tcK2 p1tcDm)
        (f := Prod.fst) (κ, y) (hcg κ hκ) contMDiffAt_fst) contMDiffAt_snd
    Nd_eq := fun _ _ _ => rfl
    Nc_eq := fun _ _ _ => rfl
    holD := fun _ _ => p1bxMd_holo _
    holC := fun _ _ => p1bxMd_holo _
    target := ⟨hnear.isOpen, hnear.ghost, hnear.ghost,
      hnear.near.mono fun y h l hl => ⟨(h l hl).2, (h l hl).2⟩⟩
    lf_smooth := (hPs.of_subset hGd hGV).scPair hGd ((L.l_smooth.of_subset hGd hGV).scPair hGd
      (L.k_smooth.of_subset hGd hGV))
    lf_maps := fun s hs => hs.1.2.2
    relP := fun s hs z hW hh => by
      have h3 := hP s hs z hh
      have eG : p1hnGP (P s).1
          (p1hn10Gm (T (l s)) (T' (k s)) (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s)))
          (p1hn10Gg (T (l s)) (T' (k s)) (p1ttCg p1tcK1 p1tcK2 p1tcDm (P s))) z = g :=
        p1hnGP_near (hla' s hs) (S₀ := Sg) (fun y hy => (hSg y hy _ hs.1.2.2).1)
          (fun y hy => (hSg y hy _ hs.1.2.2).2)
          (fun h => (hεgS _ ⟨h, hla' s hs⟩ ((hsm s hs).trans_le
            ((min_le_left _ _).trans (min_le_right _ _)))).2) hW (hHrg.trans_le hh)
      rw [eG] at h3
      exact h3
    relM := fun s hs z hW => by
      have eG : (p1hn10Gg (T (l s)) (T' (k s)) (p1ttCg p1tcK1 p1tcK2 p1tcDm (P s))) z =
          p1hnGM (P s).1 (p1hn10Gm (T (l s)) (T' (k s)) (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s)))
          (p1hn10Gg (T (l s)) (T' (k s)) (p1ttCg p1tcK1 p1tcK2 p1tcDm (P s))) z :=
        (p1hnGM_far (hla' s hs) hW).symm
      by_cases h0 : a s = 0
      · rw [p1bxMM, if_pos ((hz s hs).2 h0), p1bxMM, if_pos h0, hr' s (hGV hs), hr s (hGV hs)]
        exact p1kb6_ap (((L.rel s (hGV hs)).rel_zero h0).2.2.2 z)
      · have h0' : (P s).1 ≠ 0 := fun h => h0 ((hz s hs).1 h)
        have hb := p1bx11_mem (hla s hs) h0
        have hy : Hr ≤ p1nsHt (t4kI (P s).1 z) := by
          by_contra hc'
          exact hW.resolve_left h0' ((hεS (P s).1 ⟨h0', hla' s hs⟩
            ((hsm s hs).trans_le ((min_le_left _ _).trans (min_le_left _ _)))).1 _
              ((not_le.1 hc').le.trans hSr))
        have h3 := hP s hs _ hy
        rw [p1bxMP, if_neg h0', p1bxMP, if_neg h0] at h3
        change _ = (p1hn10Gg (T (l s)) (T' (k s)) (p1ttCg p1tcK1 p1tcK2 p1tcDm (P s)) z).φ _
        rw [eG, p1hnGM_ne h0', p1bxMM, if_neg h0', p1bxMM, if_neg h0]
        have e : t4kI (a s) (p1bwtC (P s) z) = p1bwtD (P s) (t4kI (P s).1 z) := by
          rw [hconj s hs h0 z, t4kI_invol hb]
        rw [e]
        exact h3 }

end Tr

end GWMemoir
