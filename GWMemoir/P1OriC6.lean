import GWMemoir.P1Mob3
import GWMemoir.Torus4GlobF1

/-!
# Theorem 1.12 for `Z̄_{0,3}(ℙ¹, [ℙ¹])`, degree `1`: the marked values of the holomorphic corner
objects of type `10` stay apart for gluing parameters away from `0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9) and
§3.1 (Definition 3.9, p. 70), for the corner charts `C_{s,j}` over `a₁ ≠ 0 = a₂`.

A holomorphic object `p1CObjF` of type `10` with small section is in the ghost-bubble normal form
`P1ClsNNF (p1NMain m) c` (`GWMemoir.p1mob3_C10_nf`), and its proof gives `c` explicitly: the
glued map on the main sphere is `h ∘ S_{a₁}` with `S_{a₁}` the scaling (`p1c8ScAut`, it keeps
`e₂`) and `h = M_t` a Möbius map with `t` close to `(e₀, e₁, e₂)`; so
`c₀ = M_κ(M_t(S_{a₁} e₀))` and `c₂ = M_κ(M_t(e₂))` (`p1orie_C10_nf`).

`S_{a₁} e₀ = χ⁻¹(c(a₁)) ≠ e₂` and `a ↦ c(a)` is continuous off `0`, `(t, y) ↦ M_t(y)` is
continuous on `Conf₃ × S²`, so on the compact set of the `t` with `d(tᵢ, eᵢ) ≤ 1/4` and the
`ρ ≤ |a| ≤ 1/2` the distance `d(c₀, c₂)` has a positive minimum (`p1orie_spread_lb`).  Together:
for every corner chart there is `r > 0` such that for every centre `κ` and `ρ > 0` the two
values `c₀ ≠ c₂` of the holomorphic objects of type `10` with `|a₁| ≥ ρ` and section of norm
below `r` lie at distance at least some `d > 0` (`p1orie_C10_far`).

## Main results

* **`p1orie_C10_nf`**: `p1mob3_C10_nf` with `c₀`, `c₂` in terms of `S_{a₁}`, `M_t`, `M_κ`;
* `p1orie_Sc_pt0`, `p1orie_continuousOn_Sc`, `p1orie_Sc_ne`: `S_a e₀ = χ⁻¹(c(a)) ≠ e₂`,
  continuous in `a ≠ 0`;
* **`p1orie_spread_lb`**: the positive lower bound on the compact set;
* **`p1orie_C10_far`**: the lower bound `d(c₀, c₂) ≥ d` at the holomorphic objects of type `10`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength)

/-! ## 1. The normal form of type `10` with its values -/

section NF10

/-- **The holomorphic objects of a corner chart over `a₁ ≠ 0`, `a₂ = 0` with small section, with
their marked values**: `p1mob3_C10_nf`, and the centre `c` of the normal form has
`c₀ = M_κ(M_t(S_{a₁} e₀))`, `c₂ = M_κ(M_t(e₂))` for a configuration `t` with `d(tᵢ, eᵢ) < ε₀`. -/
theorem p1orie_C10_nf (C : NTChart chain3 ntCentre3) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ r > 0, ∀ {κ : p1Conf3} {rc : ℝ}
    (hR : P1coRad C κ rc) {β : ℝ → ℝ} (hβ : IsCutoff β) (q : p1coO C rc) (m : Fin 3),
      q.1.1.1 ≠ 0 → q.1.1.2 = 0 → ‖q.1.2‖ < r →
      (p1CObjF hR hβ q (p1cdTau m)).IsHolomorphic jStd →
        ∃ (c t : p1Conf3), P1ClsNNF (p1CObjF hR hβ q (p1cdTau m)) (p1NMain m) c ∧
          (∀ i, dist (p1Pt t i) (pt i) < ε₀) ∧
          p1Pt c 0 = p1Mob κ (p1Mob t (p1cgSc q.1.1.1 (pt 0))) ∧
          p1Pt c 2 = p1Mob κ (p1Mob t (pt 2)) := by
  obtain ⟨ε, hε, Hid⟩ := p1mob3_mob_near
  obtain ⟨ε', hε', Hpt⟩ := p1mob3_gl_pt (lt_min hε hε₀)
  set ε₃ := min ε' (1 / 4) with hε₃
  have hε₃0 : 0 < ε₃ := lt_min hε' (by norm_num)
  have hε₃1 : ε₃ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨r, hr, hcl⟩ := p1c7_corner_close C hε₃0
  refine ⟨r, hr, fun {κ rc} hR {β} hβ q m h₁ h₂ hx hhol => ?_⟩
  obtain ⟨hst, e⟩ := p1cls_forget_congr (p1cdLab (p1cdTau m)) (p1CObj_of_10 hR hβ q h₁ h₂)
    (p1CObj_forget hR hβ q (p1cdTau m))
  have e' : p1CObjF hR hβ q (p1cdTau m) = _ := e
  rw [e'] at hhol ⊢
  have hη : P1crSmall C (ntocEta C q.1.2) := (hR.adm q.1.2 (p1co_lt q)).small
  set u := ntExp ntCentre3 C.L (ntocEta C q.1.2) with hudef
  set a₁ := q.1.1.1 with ha₁def
  have hah : ‖a₁‖ < 1 / 2 := p1co_half₁ q
  obtain ⟨⟨hGh, hGd⟩, ⟨hCh, hCd⟩⟩ :=
    p1c8_corner_mdiff10 (κ := κ) hβ h₁ (p1co_half₁ q) hη (fun z => hhol z)
  have hcl' : ∀ z, dist (u z) (ntCentre3.fold z) < ε₃ := hcl q.1.2 hx
  have hmain : ∀ z, dist (u (NTSph.comp chain3.k 0 z)) z < ε₃ := fun z => by
    have h1 := hcl' (NTSph.comp chain3.k 0 z)
    rwa [p1c7_fold_main] at h1
  have hgh : ∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ z,
      dist (u (NTSph.comp chain3.k v z)) (pt 2) < ε₃ := fun v hv z => by
    have h1 := hcl' (NTSph.comp chain3.k v z)
    rwa [ntCentre3.fold_ghost (p1cls_notMem_main hv)] at h1
  have hW1 : ∀ z, dist (p1cgW1 u (Sum.inl z)) (id z) < ε₃ := hmain
  have hW1' : ∀ z, dist (p1cgW1 u (Sum.inr z)) (pt 2) < ε₃ := hgh 1 (by decide)
  set G := p1cgGl10 u β a₁ ∘ Sum.inl with hG
  set S := p1c8ScAut a₁ with hS
  set h : S2 → S2 := G ∘ S.ψ with hh
  have hhe : ∀ y, h y = p1NGl β a₁ (p1cgW1 u) y := fun y => by
    change p1NGl β a₁ (p1cgW1 u) (p1cgSc a₁ (S.ψ y)) = _
    rw [show p1cgSc a₁ (S.ψ y) = y from S.right y]
  have hhd : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y := fun y =>
    (hGd _).comp y ((S.smooth_ψ y).mdifferentiableAt (by simp))
  have hhh : sphere3.dbar jStd h = 0 := p1c8_dbar_comp_aut S.symm hGd hGh
  have hhc : ∀ y, dist (h y) y < 1 := fun y => by
    rw [hhe]
    have := p1mob3_gl_closeF hβ h₁ hah hε₃1 id (p1cgW1 u) p1mob3_id_neck hW1 hW1' y
    change dist _ y < _ at this
    linarith
  have hhp' : ∀ i, dist (h (pt i)) (pt i) < min ε ε₀ := fun i => by
    rw [hhe]
    exact Hpt hβ a₁ h₁ hah (p1cgW1 u) (fun z => (hW1 z).trans_le (min_le_left _ _))
      (fun z => (hW1' z).trans_le (min_le_left _ _)) i
  have hhp : ∀ i, dist (h (pt i)) (pt i) < ε := fun i => (hhp' i).trans_le (min_le_left _ _)
  obtain ⟨hq, eq⟩ := Hid h hhd hhh hhc hhp
  set t : p1Conf3 := ⟨p1clsTrip h, hq⟩ with htdef
  set Ψ := p1MAutComp S (p1MAutComp (p1MobAut t) (p1MobAut κ)) with hΨ
  have hGt : ∀ y, G y = p1Mob t (S.φ y) := fun y => by
    have e1 := congrFun eq (S.φ y)
    have e2 : h (S.φ y) = G y := by
      change G (S.ψ (S.φ y)) = G y
      rw [S.left]
    rw [← e2, ← e1]
  have hΨG : ∀ y, Ψ.φ y = p1Mob κ (G y) := fun y => by
    change p1Mob κ (p1Mob t (S.φ y)) = p1Mob κ (G y)
    rw [hGt]
  have hinj : Injective Ψ.φ := Function.LeftInverse.injective Ψ.left
  have hne : ∀ {i j : Fin 3}, i ≠ j → Ψ.φ (pt i) ≠ Ψ.φ (pt j) := fun hij e =>
    hij (pt_injective (hinj e))
  let c : p1Conf3 := ⟨(Ψ.φ (pt 0), Ψ.φ (pt 1), Ψ.φ (pt 2)), hne (by decide), hne (by decide),
    hne (by decide)⟩
  have hc : Ψ.φ = p1Mob c := p1Mob_unique c Ψ fun i => by fin_cases i <;> rfl
  have hmiss : ∀ z, (p1cgGl10 u β a₁ ∘ Sum.inr) z ≠ -pt 2 := fun z e => by
    have h1 : dist (p1cgGl10 u β a₁ (Sum.inr z)) (pt 2) < 1 :=
      (hgh 2 (by decide) z).trans_le (by linarith)
    change p1cgGl10 u β a₁ (Sum.inr z) = -pt 2 at e
    rw [e, p1c7_dist_neg] at h1
    norm_num at h1
  have hconst := p1cls_const_of_ne hCd hCh hmiss
  have hm := (p1CObj10F (hR.adm _ (p1co_lt q)) hβ κ (p1cdTau m) h₁ (p1co_half₁ q)).matching
    (Sum.inl (pt 2)) (Sum.inr (pt 2)) (Set.mem_singleton _)
  change p1Mob κ (p1cgGl10 u β a₁ (Sum.inl (pt 2))) =
    p1Mob κ (p1cgGl10 u β a₁ (Sum.inr (pt 2))) at hm
  refine ⟨c, t, ⟨p1c8Iso10 m h₁ (p1co_half₁ q), fun x => ?_⟩, fun i => ?_, ?_, ?_⟩
  · rcases x with y | y
    · change p1Mob c y = p1Mob κ (G y)
      rw [← hc, hΨG]
    · change p1NCentreU c (Sum.inr (p1Mob (p1c8P m) y)) =
        p1Mob κ (p1cgGl10 u β a₁ (Sum.inr y))
      rw [p1NCentreU_inr]
      change Ψ.φ (pt 2) = _
      rw [hΨG]
      exact hm.trans (congrArg (p1Mob κ) (hconst (pt 2) y))
  · have e : p1Pt t i = h (pt i) := by fin_cases i <;> rfl
    rw [e]
    exact (hhp' i).trans_le (min_le_right _ _)
  · change Ψ.φ (pt 0) = _
    rw [hΨG, hGt]
    rfl
  · change Ψ.φ (pt 2) = _
    rw [hΨG, hGt]
    change p1Mob κ (p1Mob t (p1cgSc a₁ (pt 2))) = _
    rw [p1cgSc_pt2]

end NF10

/-! ## 2. The scaled point `S_a e₀` -/

section Sc

/-- `S_a e₀ = χ⁻¹(c(a))`. -/
lemma p1orie_Sc_pt0 (a : ℂ) : p1cgSc a (pt 0) = nodeU_chart.symm (nodeSa_c a) := by
  rw [← nodeSa_chi_symm_one, p1cgSc_chi, mul_one]

/-- `S_a e₀ ≠ e₂`. -/
lemma p1orie_Sc_ne (a : ℂ) : p1cgSc a (pt 0) ≠ pt 2 := by
  intro e
  rw [p1orie_Sc_pt0, ← nodeSa_chi_symm_zero] at e
  have := congrArg nodeU_chart e
  rw [nodeSa_chi_chi_symm, nodeSa_chi_chi_symm] at this
  exact nodeSa_c_ne_zero a this

/-- `a ↦ S_a e₀` is continuous off `0`. -/
lemma p1orie_continuousOn_Sc : ContinuousOn (fun a : ℂ => p1cgSc a (pt 0)) {a | a ≠ 0} := by
  intro a ha
  have hc : ContinuousAt nodeSa_c a :=
    (t4kc_contDiff.contDiffAt.congr_of_eventuallyEq
      (by filter_upwards [isOpen_ne.mem_nhds ha] with a' ha' using (t4kc_eq ha').symm)
      : ContDiffAt ℝ ∞ nodeSa_c a).continuousAt
  have hs : ContinuousAt nodeU_chart.symm (nodeSa_c a) :=
    nodeU_chart.continuousAt_symm (mem_univ _)
  refine (ContinuousAt.continuousWithinAt ?_)
  have e : (fun a : ℂ => p1cgSc a (pt 0)) = fun a => nodeU_chart.symm (nodeSa_c a) :=
    funext p1orie_Sc_pt0
  rw [e]
  exact hs.comp hc

end Sc

/-! ## 3. The lower bound on the compact set -/

section Bound

/-- The configurations near `(e₀, e₁, e₂)` and the gluing parameters with `ρ ≤ |a| ≤ 1/2`. -/
def p1orieKc (ρ : ℝ) : Set (p1Conf3 × ℂ) :=
  {p | (∀ i, dist (p1Pt p.1 i) (pt i) ≤ 1 / 4) ∧ ρ ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 1 / 2}

/-- The same set in `(S² × S² × S²) × ℂ`. -/
def p1orieKc' (ρ : ℝ) : Set ((S2 × S2 × S2) × ℂ) :=
  {p | (dist p.1.1 (pt 0) ≤ 1 / 4 ∧ dist p.1.2.1 (pt 1) ≤ 1 / 4 ∧ dist p.1.2.2 (pt 2) ≤ 1 / 4) ∧
    ρ ≤ ‖p.2‖ ∧ ‖p.2‖ ≤ 1 / 2}

lemma p1orieKc'_compact (ρ : ℝ) : IsCompact (p1orieKc' ρ) := by
  have h1 : IsCompact {t : S2 × S2 × S2 |
      dist t.1 (pt 0) ≤ 1 / 4 ∧ dist t.2.1 (pt 1) ≤ 1 / 4 ∧ dist t.2.2 (pt 2) ≤ 1 / 4} := by
    refine IsClosed.isCompact ?_
    refine (isClosed_le (continuous_fst.dist continuous_const) continuous_const).inter
      ((isClosed_le ((continuous_fst.comp continuous_snd).dist continuous_const)
        continuous_const).inter
      (isClosed_le ((continuous_snd.comp continuous_snd).dist continuous_const)
        continuous_const))
  have h2 : IsCompact {a : ℂ | ρ ≤ ‖a‖ ∧ ‖a‖ ≤ 1 / 2} := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 / 2)).subset fun a ha => ?_
      rw [mem_closedBall, dist_zero_right]; exact ha.2
  exact h1.prod h2

lemma p1orieKc_compact (ρ : ℝ) : IsCompact (p1orieKc ρ) := by
  have hemb : Topology.IsInducing (Prod.map (Subtype.val : p1Conf3 → S2 × S2 × S2) (id : ℂ → ℂ)) :=
    Topology.IsInducing.subtypeVal.prodMap Topology.IsInducing.id
  rw [hemb.isCompact_iff]
  convert p1orieKc'_compact ρ using 1
  ext ⟨t, a⟩
  constructor
  · rintro ⟨⟨t', a'⟩, ⟨ht, ha⟩, e⟩
    simp only [Prod.map, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨⟨ht 0, ht 1, ht 2⟩, ha⟩
  · rintro ⟨⟨h0, h1, h2⟩, ha⟩
    have hc : t ∈ p1Conf3 := p1cls_conf_of_close (h0.trans_lt (by norm_num))
      (h1.trans_lt (by norm_num)) (h2.trans_lt (by norm_num))
    refine ⟨(⟨t, hc⟩, a), ⟨fun i => ?_, ha⟩, rfl⟩
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- The distance `d(M_κ(M_t(S_a e₀)), M_κ(M_t(e₂)))`. -/
def p1orieF (κ : p1Conf3) (p : p1Conf3 × ℂ) : ℝ :=
  dist (p1Mob κ (p1Mob p.1 (p1cgSc p.2 (pt 0)))) (p1Mob κ (p1Mob p.1 (pt 2)))

lemma p1orieF_pos (κ : p1Conf3) (p : p1Conf3 × ℂ) : 0 < p1orieF κ p := by
  refine dist_pos.2 fun e => ?_
  exact p1orie_Sc_ne p.2 (p1Mob_injective p.1 (p1Mob_injective κ e))

lemma p1orie_continuous_mob (y : S2) : Continuous fun p : p1Conf3 × ℂ => p1Mob p.1 y := by
  have hM : Continuous (fun q : p1Conf3 × S2 => p1Mob q.1 q.2) := contMDiff_p1Mob.continuous
  have : Continuous (fun p : p1Conf3 × ℂ => ((p.1, y) : p1Conf3 × S2)) :=
    continuous_fst.prodMk continuous_const
  have h := hM.comp this
  exact h

lemma p1orieF_continuousOn (κ : p1Conf3) {ρ : ℝ} (hρ : 0 < ρ) :
    ContinuousOn (p1orieF κ) (p1orieKc ρ) := by
  have hM : Continuous (fun q : p1Conf3 × S2 => p1Mob q.1 q.2) := contMDiff_p1Mob.continuous
  have hK : Continuous (p1Mob κ) := (contMDiff_p1Mob_left κ).continuous
  have hS : ContinuousOn (fun p : p1Conf3 × ℂ => p1cgSc p.2 (pt 0)) (p1orieKc ρ) := by
    refine p1orie_continuousOn_Sc.comp continuous_snd.continuousOn fun p hp => ?_
    change p.2 ≠ 0
    intro e
    have := hp.2.1
    rw [e, norm_zero] at this
    linarith
  have h0 : ContinuousOn (fun p : p1Conf3 × ℂ => ((p.1, p1cgSc p.2 (pt 0)) : p1Conf3 × S2))
      (p1orieKc ρ) :=
    continuous_fst.continuousOn.prodMk hS
  have h1 : ContinuousOn (fun p : p1Conf3 × ℂ => p1Mob κ (p1Mob p.1 (p1cgSc p.2 (pt 0))))
      (p1orieKc ρ) := by
    have := hM.comp_continuousOn h0
    exact hK.comp_continuousOn this
  have h2 : Continuous (fun p : p1Conf3 × ℂ => p1Mob κ (p1Mob p.1 (pt 2))) :=
    hK.comp (p1orie_continuous_mob _)
  exact continuous_dist.comp_continuousOn (h1.prodMk h2.continuousOn)

/-- **The lower bound on the compact set**: for every centre `κ` and `ρ > 0` there is `d > 0`
with `d ≤ d(M_κ(M_t(S_a e₀)), M_κ(M_t(e₂)))` for every configuration `t` with `d(tᵢ, eᵢ) ≤ 1/4`
and every `ρ ≤ |a| ≤ 1/2`. -/
theorem p1orie_spread_lb (κ : p1Conf3) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ d > 0, ∀ t : p1Conf3, (∀ i, dist (p1Pt t i) (pt i) ≤ 1 / 4) → ∀ a : ℂ, ρ ≤ ‖a‖ →
      ‖a‖ ≤ 1 / 2 →
        d ≤ dist (p1Mob κ (p1Mob t (p1cgSc a (pt 0)))) (p1Mob κ (p1Mob t (pt 2))) := by
  by_cases hne : (p1orieKc ρ).Nonempty
  · obtain ⟨p₀, hp₀, hmin⟩ :=
      (p1orieKc_compact ρ).exists_isMinOn hne (p1orieF_continuousOn κ hρ)
    refine ⟨p1orieF κ p₀, p1orieF_pos κ p₀, fun t ht a ha1 ha2 => ?_⟩
    have hm : (t, a) ∈ p1orieKc ρ := ⟨ht, ha1, ha2⟩
    have h := hmin hm
    exact h
  · refine ⟨1, one_pos, fun t ht a ha1 ha2 => ?_⟩
    have hm : (t, a) ∈ p1orieKc ρ := ⟨ht, ha1, ha2⟩
    exact absurd ⟨_, hm⟩ hne

end Bound

/-! ## 4. The holomorphic objects of type `10` far from `a₁ = 0` -/

/-- **The marked values of the holomorphic objects of type `10` with `|a₁| ≥ ρ` stay apart**:
for every corner chart `C` there is `r > 0` such that for every centre `κ` and `ρ > 0` there is
`d > 0`: a holomorphic object `p1CObjF hR hβ q τ_m` with `a₁ ≠ 0 = a₂`, `|a₁| ≥ ρ` and
`‖x‖ < r` is in the normal form `P1ClsNNF (p1NMain m) c` with `d ≤ d(c₀, c₂)`. -/
theorem p1orie_C10_far (C : NTChart chain3 ntCentre3) :
    ∃ r > 0, ∀ (κ : p1Conf3) {ρ : ℝ}, 0 < ρ → ∃ d > 0, ∀ {rc : ℝ}
    (hR : P1coRad C κ rc) {β : ℝ → ℝ} (hβ : IsCutoff β) (q : p1coO C rc) (m : Fin 3),
      q.1.1.1 ≠ 0 → q.1.1.2 = 0 → ρ ≤ ‖q.1.1.1‖ → ‖q.1.2‖ < r →
      (p1CObjF hR hβ q (p1cdTau m)).IsHolomorphic jStd →
        ∃ c : p1Conf3, P1ClsNNF (p1CObjF hR hβ q (p1cdTau m)) (p1NMain m) c ∧
          d ≤ dist (p1Pt c 0) (p1Pt c 2) := by
  obtain ⟨r, hr, H⟩ := p1orie_C10_nf C (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨r, hr, fun κ {ρ} hρ => ?_⟩
  obtain ⟨d, hd, Hd⟩ := p1orie_spread_lb κ hρ
  refine ⟨d, hd, fun {rc} hR {β} hβ q m h₁ h₂ hρa hx hhol => ?_⟩
  obtain ⟨c, t, hc, ht, e0, e2⟩ := H hR hβ q m h₁ h₂ hx hhol
  refine ⟨c, hc, ?_⟩
  rw [e0, e2]
  exact Hd t (fun i => (ht i).le) _ hρa (p1co_half₁ q).le

/-- **Witness**: the hypotheses on the gluing parameter in `p1orie_C10_far` are met by
`a₁ = ρ ≤ 1/2`, `a₂ = 0`. -/
theorem p1orie_C10_far_witness {ρ : ℝ} (hρ : 0 < ρ) :
    ((ρ : ℂ)) ≠ 0 ∧ ρ ≤ ‖((ρ : ℂ))‖ := by
  refine ⟨Complex.ofReal_ne_zero.2 hρ.ne', ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]

end GWMemoir
