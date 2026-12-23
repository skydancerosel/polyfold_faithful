import GWMemoir.P1Kd5
import GWMemoir.P1Kb8
import GWMemoir.P1Hw5
import GWMemoir.P1BunWa7

/-!
# The data of the fibre maps for families of twists

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52), Theorem 2.57 (pp. 57–58) and Lemma 3.15 (p. 73).  The twist of an object with one node
of a chart on the chain of three spheres depends on the gluing parameter of the other node, so the
lifts of `GWMemoir.P1Hw3` have twists `T(l(s))`, `T'(K(s))` which depend on the point.

* **`p1kd6_near`**: the changes of the target `M_{T'(y)}⁻¹ M_{T(M_e y)}` for two families of twists
  are smooth families which are constant near the node;
* `p1kd6_cz`: the equation `c(a) = e^{2π(d₋ - d₊)} c(a')` of the gluing parameters along a lift;
* **`p1kd6_exists_tr`**: a lift gives the data `P1hnTr` of the fibre maps near a point over `a = 0`,
  with the discs `P1kaDisc`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory
open GWMemoir.Neck.Trans257

noncomputable section

namespace GWMemoir

/-! ## 1. The changes of the target -/

section Near

variable {Q R Pa : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [NormedAddCommGroup R]
  [NormedSpace ℝ R] [NormedAddCommGroup Pa] [NormedSpace ℝ Pa]

/-- **The changes of the target between two families of twists**, near a parameter whose domain maps
keep the node. -/
theorem p1kd6_near {T : Q → P1hdTw twoSpheres} {T' : R → P1hdTw twoSpheres} {Λ : Set Q} {Λ' : Set R}
    {ρ ρ' : ℝ} (HT : P1hwTw T Λ ρ) (HT' : P1hwTw T' Λ' ρ') {Λa : Set Pa} (hΛ : IsOpen Λa)
    {cf cg : Pa → p1Conf3} (hcf : ∀ κ ∈ Λa, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cf κ)
    (hcg : ∀ κ ∈ Λa, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ cg κ) {κ₀ : Pa} (hκ₀ : κ₀ ∈ Λa) {l₀ : Q} {k₀ : R}
    (hl₀ : l₀ ∈ Λ) (hk₀ : k₀ ∈ Λ')
    (hf : p1Mob (cf κ₀) (pt 2) = pt 2) (hg : p1Mob (cg κ₀) (pt 2) = pt 2) :
    ∃ (g : HolAutS2) (Λg : Set (Pa × Q × R)), (κ₀, l₀, k₀) ∈ Λg ∧
      P1hnNear g (fun q => p1hn10Gm (T q.2.1) (T' q.2.2) (cf q.1))
        (fun q => p1hn10Gg (T q.2.1) (T' q.2.2) (cg q.1)) Λg := by
  have S1 := HT.comp (R := Pa × Q × R) (φ := fun q => q.2.1) (contDiff_fst.comp contDiff_snd)
  have S2' := HT'.comp (R := Pa × Q × R) (φ := fun q => q.2.2) (contDiff_snd.comp contDiff_snd)
  obtain ⟨c₀, hn⟩ := HT.near
  obtain ⟨c₀', hn'⟩ := HT'.near
  obtain ⟨N₁, hN₁, h₁, e₁⟩ := p1he_ev_mob (hcf κ₀ hκ₀) hf hn
  obtain ⟨N₂, hN₂, h₂, e₂⟩ := p1he_ev_mob (hcg κ₀ hκ₀) hg hn
  have sm : ∀ {i : S2 → S22} {h : Pa → p1Conf3},
      (∀ q ∈ (fun q : Pa × Q × R => q.2.1) ⁻¹' Λ, ∀ y,
        ContMDiffAt (𝓘(ℝ, Pa × Q × R).prod 𝓘(ℝ, E2)) p1I3 ∞
          (fun p : (Pa × Q × R) × S2 => (T p.1.2.1).c (i p.2)) (q, y)) →
      (∀ κ ∈ Λa, ContMDiffAt 𝓘(ℝ, Pa) p1I3 ∞ h κ) → ∀ q : Pa × Q × R, q.1 ∈ Λa → q.2.1 ∈ Λ →
        ∀ y : S2, ContMDiffAt (𝓘(ℝ, Pa × Q × R).prod 𝓘(ℝ, E2)) p1I3 ∞
          (fun p : (Pa × Q × R) × S2 => (T p.1.2.1).c (i (p1Mob (h p.1.1) p.2))) (q, y) :=
    fun {i h} hc hh q hq hq' y => by
      have hfs : ContMDiffAt (𝓘(ℝ, Pa × Q × R).prod 𝓘(ℝ, E2)) p1I3 ∞
          (fun p : (Pa × Q × R) × S2 => h p.1.1) (q, y) :=
        ContMDiffAt.comp (I' := 𝓘(ℝ, Pa × Q × R)) (g := fun q : Pa × Q × R => h q.1)
          (f := Prod.fst) (q, y) (p1he_smooth_fst (hh _ hq)) contMDiffAt_fst
      exact ContMDiffAt.comp (I' := 𝓘(ℝ, Pa × Q × R).prod 𝓘(ℝ, E2))
        (g := fun p : (Pa × Q × R) × S2 => (T p.1.2.1).c (i p.2))
        (f := fun p : (Pa × Q × R) × S2 => ((p.1, p1Mob (h p.1.1) p.2) : (Pa × Q × R) × S2)) (q, y)
        (hc q hq' _) (contMDiffAt_fst.prodMk (p1hd_mob_smoothAt hfs contMDiffAt_snd))
  have hO : IsOpen ((N₁ ∩ N₂ ∩ Λa) ×ˢ (Λ ×ˢ Λ')) :=
    ((hN₁.inter hN₂).inter hΛ).prod (HT.isOpen.prod HT'.isOpen)
  refine ⟨p1hnAut c₀ c₀', (N₁ ∩ N₂ ∩ Λa) ×ˢ (Λ ×ˢ Λ'), ⟨⟨⟨h₁, h₂⟩, hκ₀⟩, hl₀, hk₀⟩,
    p1hnNear_of hO
      (cm := fun q y => (T q.2.1).c (Sum.inl (p1Mob (cf q.1) y) : S22))
      (cm' := fun q y => (T' q.2.2).c (Sum.inl y : S22))
      (cg := fun q y => (T q.2.1).c (Sum.inr (p1Mob (cg q.1) y) : S22))
      (cg' := fun q y => (T' q.2.2).c (Sum.inr y : S22))
      (fun q hq y => sm (i := Sum.inl) S1.main_smooth hcf q hq.1.2 hq.2.1 y)
      (fun q hq y => S2'.main_smooth q hq.2.2 y)
      (fun q hq y => sm (i := Sum.inr) S1.ghost_smooth hcg q hq.1.2 hq.2.1 y)
      (fun q hq y => S2'.ghost_smooth q hq.2.2 y) ?_⟩
  filter_upwards [e₁, e₂, hn'] with y a₁ a₂ a₃ q hq
  exact ⟨(a₁ _ hq.1.1.1 _ hq.2.1).1, (a₃ _ hq.2.2).1, (a₂ _ hq.1.1.2 _ hq.2.1).2, (a₃ _ hq.2.2).2⟩

end Near

/-! ## 2. The gluing parameters along a lift -/

/-- **The equation of the gluing parameters** follows from the relation of the domain maps. -/
theorem p1kd6_cz {p : ℂ × P1tcW} {a : ℂ} (hp : p ∈ p1ttLa p1tcK1 p1tcK2) (hz : a = 0 ↔ p.1 = 0)
    (hd : (Complex.exp (2 * Real.pi * (p1tcDm p - p1tcDp p)), p.1) ∈ p1pmDom)
    (hc : a ≠ 0 → ∀ y, p1tcD p (p1ng1Inv (nodeSa_c p.1) y) = p1ng1Inv (nodeSa_c a) (p1tcC p y)) :
    sdnl_cZ a = Complex.exp (2 * Real.pi * (p1tcDm p - p1tcDp p)) * sdnl_cZ p.1 := by
  by_cases ha : a = 0
  · rw [ha, hz.1 ha, sdnl_cZ_zero, mul_zero]
  have hp1 : p.1 ≠ 0 := fun h => ha (hz.2 h)
  have h1 := p1pm_cZ hd
  set b := p1pm (Complex.exp (2 * Real.pi * (p1tcDm p - p1tcDp p))) p.1 with hb
  have hb0 : b ≠ 0 := fun h => by
    rw [h, sdnl_cZ_zero] at h1
    exact mul_ne_zero (Complex.exp_ne_zero _) (fun h => hp1 (p1pm_cZ_eq_zero.1 h)) h1.symm
  have h2 := p1tt_conj hp hp1 hb0 h1
    (p1MobInv (p1ttCg p1tcK1 p1tcK2 p1tcDm p) (p1ttU 1))
  have h3 := hc ha (p1MobInv (p1ttCg p1tcK1 p1tcK2 p1tcDm p) (p1ttU 1))
  replace h2 := h3.symm.trans h2
  change p1ng1Inv (nodeSa_c a) (p1Mob _ _) = _ at h2
  rw [p1Mob_p1MobInv, p1tc1_inv_U, p1tc1_inv_U, mul_one, mul_one] at h2
  have h4 := congrArg nodeU_chart h2
  rw [nodeSa_chi_chi_symm, nodeSa_chi_chi_symm] at h4
  rw [← h1, sdnl_cZ_eq ha, sdnl_cZ_eq hb0, h4]

/-! ## 3. The data of the fibre maps -/

section Tr

variable (C : NTChart sphTree2 ntCentre2)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {hD : P1NDense hA C.δ C.h0 C.hmono}
  {Bt : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hB : IsStdNeck Bt}
  {hDB : P1NDense hB C.δ C.h0 C.hmono} {hGC : GlueCharts Bt} {hσD : P1NSigDisc Bt}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}
  {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

set_option hygiene false in
local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "EB" => p1NEuSc hB C.δ C.h0 C.hmono hDB
set_option hygiene false in
local notation "SS" => (parDom V W) 0

variable {m : ℂ → Fin 3 → ℂ} {T : Q → P1hdTw twoSpheres} {T' : ℂ → P1hdTw twoSpheres}
  {Λ : Set Q} {Λ' : Set ℂ} {ρ ρ' : ℝ} {N₂ : Set (EB 0)} {a : SS → ℂ} {l : SS → Q} {x : SS → EA 0}
  {w : SS → Fin 3 → ℂ} {s₀ : SS} {x₀' : EB 0} {K₀ : ℂ} {V₁ : Set SS} {P : SS → ℂ × P1tcW}
  {K : SS → ℂ} {X : SS → EB 0}

/-- The relations of the maps along a lift. -/
lemma p1kd6_rel (L : P1hwLift (S := parDom V W) hA hD hB hDB hGC hσD isCutoff_stdCutoff m T T' Λ' N₂
    a l x w s₀ x₀' K₀ V₁ P K X) {s : SS} (hs : s ∈ V₁) :
    P1kbRel C hA hD hB hDB (T (l s)) (T' (K s)) (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s))
      (p1ttCg p1tcK1 p1tcK2 p1tcDm (P s)) (a s) (P s).1 (x s) (X s) where
  zero_main := L.rel_zero_main s hs
  zero_ghost := L.rel_zero_ghost s hs
  ne := L.rel_ne s hs
  conj := L.conj s hs

set_option maxHeartbeats 1600000 in
-- the neck data, the target maps and the relations are combined
/-- **The data of the fibre maps along a lift** near a point over `a = 0`, for families of
twists. -/
theorem p1kd6_exists_tr (HT : P1hwTw T Λ ρ) (HT' : P1hwTw T' Λ' ρ')
    (L : P1hwLift (S := parDom V W) hA hD hB hDB hGC hσD isCutoff_stdCutoff m T T' Λ' N₂
      a l x w s₀ x₀' K₀ V₁ P K X)
    (has : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) V₁ a)
    (hls : IsScSmooth (E := parDom V W) (F := ScBanach.const Q) V₁ l) (hlΛ : ∀ s ∈ V₁, l s ∈ Λ)
    (hxs : IsScSmooth (E := parDom V W) (F := EA) V₁ x) :
    ∃ (g : HolAutS2) (Λg : Set ((ℂ × P1tcW) × Q × ℂ)) (h₁ : ℝ) (G : Set SS) (B : Set (ℂ × P1tcW))
      (N : ℕ) (Ψp Ψm : (ℂ × P1tcW) × (ℝ × ℝ) → ℝ × ℝ), s₀ ∈ G ∧ G ⊆ V₁ ∧
      P1hnTr C hA hD hB hDB G a (fun s => (P s).1) x X g
        (fun q => p1hn10Gm (T q.2.1) (T' q.2.2) (p1ttCf p1tcK1 p1tcK2 p1tcDp q.1))
        (fun q => p1hn10Gg (T q.2.1) (T' q.2.2) (p1ttCg p1tcK1 p1tcK2 p1tcDm q.1)) Λg
        (fun s => (P s, l s, K s)) (p1ttLa p1tcK1 p1tcK2)
        p1bwtD p1bwtC (fun p => p1tcD p.1 p.2) (fun p => p1tcC p.1 p.2) P
        (fun s => p1bwtKn h₁ (P s)) B N h₁ Ψp Ψm ∧
      ∀ s ∈ G, a s ≠ 0 → P1kaDisc (T (l s)) (T' (K s)) (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s))
        (p1ttCg p1tcK1 p1tcK2 p1tcDm (P s)) (a s) (P s).1 := by
  have Co := p1tc1_coef (P s₀).2
  obtain ⟨h₁, O, B, N, Ψp, Ψm, h1, hO, hO0, hKs, hKm, hmp, hmm, hdp, hdm, HO⟩ := p1bwt_neckL Co
  obtain ⟨q1, q2, q3, q4⟩ := p1tc_smooth
  obtain ⟨hLo, hcf, hcg⟩ := p1tt_families q1 q2 q3 q4
  have hPs := L.par_smooth
  have hP0 : (P s₀).1 = 0 := L.par_base
  have ha0 : a s₀ = 0 := (L.zero_iff s₀ L.mem).2 hP0
  have hκ₀ : P s₀ ∈ p1ttLa p1tcK1 p1tcK2 := p1tc_mem_La_zero hP0
  have f2 : p1Mob (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s₀)) (pt 2) = pt 2 := p1tt_cf_zero_at hP0
  have g2 : p1Mob (p1ttCg p1tcK1 p1tcK2 p1tcDm (P s₀)) (pt 2) = pt 2 := by
    rw [p1tc1_cg_eq]; exact p1tt_cf_zero_at hP0
  have hl₀ := hlΛ s₀ L.mem
  have hk₀ := L.K_mem s₀ L.mem
  obtain ⟨g, Λg, hs₀g, hnear⟩ := p1kd6_near HT HT' hLo hcf hcg hκ₀ hl₀ hk₀ f2 g2
  -- the discs
  have hρ := (HT.flat _ hl₀).pos
  have hρ' := (HT'.flat _ hk₀).pos
  obtain ⟨N₁, hN₁, n₁, r₁, hr₁, H₁⟩ := p1he_exists_radius (hcf _ hκ₀) f2 hρ
  obtain ⟨N₃, hN₃, n₃, r₂, hr₂, H₂⟩ := p1he_exists_radius (hcg _ hκ₀) g2 hρ
  obtain ⟨e₁, he₁, E₁⟩ := p1he_exists_thin hρ
  obtain ⟨e₂, he₂, E₂⟩ := p1he_exists_thin (lt_min hρ' (lt_min hr₁ hr₂))
  have hPc : ContinuousOn P V₁ := hPs.isSc1.isSc0.continuousOn_base
  have hac : ContinuousOn (fun s => ‖a s‖) V₁ := has.isSc1.isSc0.continuousOn_base.norm
  have hlc : ContinuousOn (fun s => (P s, l s, K s)) V₁ :=
    hPc.prodMk (hls.isSc1.isSc0.continuousOn_base.prodMk
      L.K_smooth.isSc1.isSc0.continuousOn_base)
  -- the domain of the equation of the gluing parameters
  have hec : Continuous fun p : ℂ × P1tcW =>
      (Complex.exp (2 * Real.pi * (p1tcDm p - p1tcDp p)), p.1) :=
    (Complex.continuous_exp.comp (continuous_const.mul
      (q4.continuous.sub q3.continuous))).prodMk continuous_fst
  set O' : Set (ℂ × P1tcW) := (O ∩ (p1ttLa p1tcK1 p1tcK2 ∩ (fun p : ℂ × P1tcW =>
    (Complex.exp (2 * Real.pi * (p1tcDm p - p1tcDp p)), p.1)) ⁻¹' p1pmDom)) ∩
      ((N₁ ∩ N₃) ∩ {κ | ‖κ.1‖ < e₂}) with hO'
  have hO'o : IsOpen O' := (hO.inter (hLo.inter (p1pm_isOpen_dom.preimage hec))).inter
    ((hN₁.inter hN₃).inter (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const))
  set G : Set SS := ((V₁ ∩ P ⁻¹' O') ∩ (V₁ ∩ (fun s => (P s, l s, K s)) ⁻¹' Λg)) ∩
    (V₁ ∩ (fun s => ‖a s‖) ⁻¹' Iio e₁) with hG
  have hGo : IsOpen G := ((hPc.isOpen_inter_preimage L.isOpen hO'o).inter
    (hlc.isOpen_inter_preimage L.isOpen hnear.isOpen)).inter
      (hac.isOpen_inter_preimage L.isOpen isOpen_Iio)
  have hGd : IsScDomain (parDom V W) G := (relOpen_of_isOpen hGo).isScDomain
  have hGV : G ⊆ V₁ := fun s hs => hs.2.1
  have hGO : ∀ s ∈ G, P s ∈ O := fun s hs => hs.1.1.2.1.1
  have hOd : IsScDomain (ScBanach.const (ℂ × P1tcW)) O := (relOpen_of_isOpen hO).isScDomain
  have hl' : ∀ s ∈ G, ‖(P s).1‖ < 1 / 2 := fun s hs =>
    (L.fst_lt s (hGV hs)).trans_le (saA1_le_half hGC)
  have hcz : ∀ s ∈ G, sdnl_cZ (a s) =
      Complex.exp (2 * Real.pi * (p1tcDm (P s) - p1tcDp (P s))) * sdnl_cZ (P s).1 := fun s hs =>
    p1kd6_cz hs.1.1.2.1.2.1 (L.zero_iff s (hGV hs)) hs.1.1.2.1.2.2 (L.conj s (hGV hs))
  have hab : ∀ s ∈ G, a s = p1tcB (P s) := fun s hs =>
    (HO (P s) (hGO s hs)).2.1 (a s) (hcz s hs)
  have hl : ∀ s ∈ G, ‖a s‖ < 1 / 2 := fun s hs => by
    rw [hab s hs]; exact (HO (P s) (hGO s hs)).1
  have hz : ∀ s ∈ G, (P s).1 = 0 ↔ a s = 0 := fun s hs => (L.zero_iff s (hGV hs)).symm
  have hdisc : ∀ s ∈ G, a s ≠ 0 → P1kaDisc (T (l s)) (T' (K s))
      (p1ttCf p1tcK1 p1tcK2 p1tcDp (P s)) (p1ttCg p1tcK1 p1tcK2 p1tcDm (P s)) (a s) (P s).1 :=
    fun s hs h => by
      have t1 := E₁ _ h hs.2.2
      have t2 := E₂ _ (fun e => h ((hz s hs).1 e)) hs.1.1.2.2.2
      exact ⟨ρ, ρ', min r₁ r₂, HT.flat _ (hlΛ s (hGV hs)), HT'.flat _ (L.K_mem s (hGV hs)), t1,
        t2.trans (min_le_left _ _), t2.trans (min_le_right _ _),
        fun y hy hr => H₁ _ hs.1.1.2.2.1.1 y hy (hr.trans (min_le_left _ _)),
        fun y hy hr => H₂ _ hs.1.1.2.2.1.2 y hy (hr.trans (min_le_right _ _))⟩
  have hR := fun s (hs : s ∈ G) => p1kd6_rel C L (hGV hs)
  refine ⟨g, Λg, h₁, G, B, N, Ψp, Ψm, ⟨⟨⟨L.mem, ⟨⟨?_, hκ₀, ?_⟩, ⟨n₁, n₃⟩, ?_⟩⟩, L.mem, hs₀g⟩,
    L.mem, ?_⟩, hGV, ?_, hdisc⟩
  · have e : P s₀ = ((0 : ℂ), (P s₀).2) := Prod.ext hP0 rfl
    rw [e]; exact hO0
  · change (_, (P s₀).1) ∈ p1pmDom
    rw [hP0]
    exact (p1pm_mem_W_zero (Complex.exp_ne_zero _)).1
  · change ‖(P s₀).1‖ < e₂; rw [hP0, norm_zero]; exact he₂
  · change ‖a s₀‖ < e₁; rw [ha0, norm_zero]; exact he₁
  exact
  { isOpen := hGo
    a_smooth := has.of_subset hGd hGV
    a'_smooth := p1cc_sm_comp (f := fun v : ℂ × P1tcW => v.1) contDiff_fst hGo
      (hPs.of_subset hGd hGV)
    smooth := hxs.of_subset hGd hGV
    smooth' := L.smooth.of_subset hGd hGV
    neck :=
    { one_le := h1
      maps := fun s hs => hKm (hGO s hs)
      mapP := hmp
      mapM := hmm
      dispP := hdp
      dispM := hdm
      lt_half := hl
      lt_half' := hl'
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
    target := hnear
    lf_smooth := (hPs.of_subset hGd hGV).scPair hGd ((hls.of_subset hGd hGV).scPair hGd
      (L.K_smooth.of_subset hGd hGV))
    lf_maps := fun s hs => hs.1.2.2
    relP := fun s hs z _ => p1kb6_relP C hA hD hB hDB (hR s hs) (hz s hs).symm
      (hl' s hs) (hdisc s hs) z
    relM := fun s hs w _ => p1kb6_relM C hA hD hB hDB (hR s hs) (hz s hs).symm
      (hl s hs) (hl' s hs) (hdisc s hs) w
    conj := fun s hs h0 w => p1kb6_conj C hA hD hB hDB (hR s hs)
      (p1bx11_mem (hl s hs) h0) (p1bx11_mem (hl' s hs)
        fun h => h0 ((hz s hs).1 h)) w }

end Tr

end GWMemoir
