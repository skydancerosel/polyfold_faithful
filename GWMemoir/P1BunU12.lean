import GWMemoir.P1BunU11
import GWMemoir.P1CCa21

/-!
# The fibre maps of a transition near two nodes

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52), Theorem 2.57 (p. 57), (4.18) (p. 116) and Theorem 1.12 (p. 9), for the
corner charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])`, near a stable map on the chain `A – B – C`.

* `p1buc12_relA`, …, `p1buc12_relD`: the relations of the maps away from the nodes, in the three
  charts;
* `p1buc12_geo`: the domain maps of a transition fulfil `P1bucGeo`;
* `p1buc12_cut`: the cut-offs fulfil `P1bucCut` near a point over `a₁ = a₂ = 0`;
* **`p1buc12_core`**: fibre maps, sc-smooth on a neighbourhood of a point over `a₁ = a₂ = 0`, which
  give the forms on the target of `P1bucCond`.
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

/-! ## 1. The relations away from the nodes -/

section Rel

variable {C : NTChart chain3 ntCentre3} (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
  (h1 : ∀ j, C.A.s0 j = 1) {x x' : (ntEuSc C) 0}
  {g : S2 → S2} {DA DB DC E : S2D} {a a' : ℂ × ℂ} {Θ ϖ : S2 → ℝ}
  (Q : P1bucGeo DA DB DC E a a') (K : P1bucCut Θ ϖ DA DB DC E a a')
  (R : P1bucRl g DA DB DC E a a' (p1byU (ntKEta C x)) (p1byU (ntKEta C x')))

include Q K R

lemma p1buc12_srcB (y : (ntEuSc C) 0) (w : S2) :
    p1byU (ntKEta C y) (NTSph.comp chain3.k 1 w) ∈ (φp).source :=
  p1by_src_ghost _ (by decide) w

theorem p1buc12_relA (y : S2) (hy : Θ y ≠ 1) :
    g (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x)) (Sum.inl (DA y))) =
      p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x')) (Sum.inl y) := by
  have e := R.A y fun h _ => by
    have h' : a'.1 ≠ 0 := fun e => h (Q.z₁.1 e)
    have := p1buc6_ht_I ⟨h', Q.lt₁'⟩ (z := y) (by
      rw [((K.far₁ y hy).1).resolve_left h']; exact one_ne_zero)
    linarith
  rw [p1buc6_mfar (K.sA y hy), p1buc6_mfar (K.far₁ y hy).1] at e
  rw [(p1buc9_v1A hσ x 0 (DA y)).1, (p1buc9_v1A hσ x' 0 y).1]
  exact e

theorem p1buc12_relB' (w : S2) (hy : Θ w ≠ 1) (hw : -1 / 2 ≤ p1nsHt w) :
    g (p1byU (ntKEta C x) (NTSph.comp chain3.k 1 (DB w))) =
      p1byU (ntKEta C x') (NTSph.comp chain3.k 1 w) := by
  have e := R.B w hw
  rw [p1buc6_mfar' (W := p1cgW1 (p1byU (ntKEta C x))) Q.lt₁ (p1by_src_ghost _ (by decide) _)
      (K.sB w hy),
    p1buc6_mfar' (W := p1cgW1 (p1byU (ntKEta C x'))) Q.lt₁' (p1by_src_ghost _ (by decide) _)
      (K.far₁ w hy).2] at e
  exact e

theorem p1buc12_relB (w : S2) (hy : Θ w ≠ 1) (hw : -1 / 4 ≤ p1nsHt w) :
    g (p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x)) (Sum.inr (DB w))) =
      p1bxPre (p1ccEt1 C (p1ccOA hσ 0 x')) (Sum.inr w) := by
  have h2 : -1 / 2 ≤ p1nsHt (DB w) := by
    have h := Q.ht (gwIso_R w)
    rw [Q.compat, p1bv_ht_R, p1bv_ht_R] at h
    linarith [(abs_lt.1 h).2]
  rw [(p1buc9_v1B hσ x 0 h2).1, (p1buc9_v1B hσ x' 0 (w := w) (by linarith)).1]
  exact p1buc12_relB' Q K R w hy (by linarith)

theorem p1buc12_relC (w : S2) (hy : Θ w ≠ 1) :
    g (p1bxPre (p1ccEt2 C (p1ccOB h1 0 x)) (Sum.inr (DC w))) =
      p1bxPre (p1ccEt2 C (p1ccOB h1 0 x')) (Sum.inr w) := by
  have e := R.C w fun h => by
    have h' : a'.2 ≠ 0 := fun e => h (Q.z₂.1 e)
    by_contra hc
    have h3 := (p1bz11_far_ht ⟨h', Q.lt₂'⟩ (z := t4kI a'.2 w) (by linarith)).1
    rw [((K.far₂ w hy).2).resolve_left h'] at h3
    exact zero_ne_one h3
  rw [p1buc6_mfar' (W := p1cgW2 (p1byU (ntKEta C x))) Q.lt₂ (p1by_src_ghost _ (by decide) _)
      (K.sC w hy),
    p1buc6_mfar' (W := p1cgW2 (p1byU (ntKEta C x'))) Q.lt₂' (p1by_src_ghost _ (by decide) _)
      (K.far₂ w hy).2] at e
  rw [(p1buc9_v2C x 0 _ (p1buc9_OB_inr h1 x) (DC w)).1,
    (p1buc9_v2C x' 0 _ (p1buc9_OB_inr h1 x') w).1]
  exact e

theorem p1buc12_relD (z : S2) (hy : Θ z ≠ 1) (hz : -1 / 4 ≤ p1nsHt z) :
    g (p1bxPre (p1bucEt3 C (p1bucOC h1 0 x)) (Sum.inr (E z))) =
      p1bxPre (p1bucEt3 C (p1bucOC h1 0 x')) (Sum.inr z) := by
  have h2 : -1 / 2 ≤ p1nsHt (E z) := by linarith [(abs_lt.1 (Q.ht z)).1]
  rw [(p1buc9_v3 h1 x 0 h2).1, (p1buc9_v3 h1 x' 0 (z := z) (by linarith)).1]
  by_cases hh : 1 / 4 ≤ p1nsHt z
  · have e := R.B' z hh
    rw [p1buc6_mfar (K.sB' z hy), p1buc6_mfar (K.far₂ z hy).1] at e
    exact e
  · have hr := p1bv_ht_R z
    have e := p1buc12_relB' Q K R (gwIso_R z) (fun h => by
      have := K.supp (gwIso_R z) (by rw [h]; exact one_ne_zero)
      linarith) (by linarith)
    have e2 := Q.compat (gwIso_R z)
    rw [gwIso_R_R] at e2
    change g (p1byU (ntKEta C x) (NTSph.comp chain3.k 1 (rotS ntFlip (E z)))) =
      p1byU (ntKEta C x') (NTSph.comp chain3.k 1 (rotS ntFlip z))
    rw [← p1cg_R_eq_flip, ← p1cg_R_eq_flip, e2, gwIso_R_R]
    exact e

end Rel

/-! ## 2. The domain maps and the cut-offs near the centre -/

section Near

variable {AB : ℂ × ℂ} {K1 K2 Dp Dm : ℂ × p1ccPar → ℂ} {M : ℝ} {Vw : Set p1ccPar}
  {L1 L2 Ep Em : ℂ × p1ccPar → ℂ} {M' : ℝ} {Vw' : Set p1ccPar} {N : Set (ℂ × p1ccPar)}
  (H : P1ccNd AB K1 K2 Dp Dm M Vw L1 L2 Ep Em M' Vw' N)

/-- The change of the parameters of the two necks in the domain maps. -/
lemma p1buc12_conj {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k1 k2 dp dm : ℂ × Y → ℂ}
    {κ : ℂ × Y} (hκ : κ ∈ p1ttLa k1 k2) {a : ℂ} (ha : ‖a‖ < 1 / 2) (hκ' : ‖κ.1‖ < 1 / 2)
    (h0 : κ.1 = 0 ↔ a = 0)
    (hcb : sdnl_cZ a = Complex.exp (2 * Real.pi * (dm κ - dp κ)) * sdnl_cZ κ.1) (h : a ≠ 0)
    (y : S2) : p1bxMd (p1ttCg k1 k2 dm κ) y =
      t4kI a (p1bxMd (p1ttCf k1 k2 dp κ) (t4kI κ.1 y)) := by
  have h' : κ.1 ≠ 0 := fun e => h (h0.1 e)
  have hb := p1bx11_mem ha h
  have hb' := p1bx11_mem hκ' h'
  have h2 := p1tt_conj hκ h' h hcb y
  have e1 : ∀ {b : ℂ}, b ∈ t4kΛ → ∀ y, p1ng1Inv (nodeSa_c b) y = t4kI b y := fun {b} hb y => by
    rw [p1bx19_I hb y, sdnl_cZ_eq hb.1]
  rw [e1 hb', e1 hb] at h2
  change p1Mob (p1ttCg k1 k2 dm κ) y = t4kI a (p1Mob (p1ttCf k1 k2 dp κ) (t4kI κ.1 y))
  rw [h2, t4kI_invol hb]

include H in
/-- **The domain maps of a transition fulfil `P1bucGeo`.** -/
theorem p1buc12_geo {q : ℂ × p1ccPar} (hq : q ∈ N) {a : ℂ × ℂ} (l₁ : ‖a.1‖ < 1 / 2)
    (l₂ : ‖a.2‖ < 1 / 2) (l₁' : ‖q.1‖ < 1 / 2) (l₂' : ‖q.2.1‖ < 1 / 2) (z₁ : q.1 = 0 ↔ a.1 = 0)
    (z₂ : q.2.1 = 0 ↔ a.2 = 0)
    (c₁ : sdnl_cZ a.1 = Complex.exp (2 * Real.pi * (Dm q - Dp q)) * sdnl_cZ q.1)
    (c₂ : sdnl_cZ a.2 = Complex.exp (2 * Real.pi * (Em (p1ccSw q) - Ep (p1ccSw q))) *
      sdnl_cZ q.2.1)
    (ht : ∀ y, |p1nsHt (p1Mob (p1ttCf L1 L2 Ep (p1ccSw q)) y) - p1nsHt y| < 1 / 1600) :
    P1bucGeo (p1bxMd (p1ttCf K1 K2 Dp q)) (p1bxMd (p1ttCg K1 K2 Dm q))
      (p1bxMd (p1ttCg L1 L2 Em (p1ccSw q))) (p1bxMd (p1ttCf L1 L2 Ep (p1ccSw q))) a
      (q.1, q.2.1) where
  lt₁ := l₁
  lt₂ := l₂
  lt₁' := l₁'
  lt₂' := l₂'
  z₁ := z₁
  z₂ := z₂
  compat := H.compat hq
  c₁ := p1buc12_conj (H.la1 q hq) l₁ l₁' z₁ c₁
  c₂ := p1buc12_conj (κ := p1ccSw q) (H.la2 q hq) l₂ l₂' z₂ c₂
  ht := ht

/-- The heights `p1nnHs S` tend to `1`. -/
lemma p1buc12_exists_ht {c : ℝ} (hc : c < 1) : ∃ S, c < p1nnHs S := by
  obtain ⟨b, hb⟩ := p1ng1_exists_ht_gt hc
  refine ⟨b + 1, hb.trans_eq ?_⟩
  rw [p1ng1Pt, p1nsHt_symm, norm_expPolar]; rfl

/-- **The joint smoothness of the domain maps** of neck coefficients. -/
lemma p1buc12_sm {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {f : ℂ × Y → p1Conf3} {κ : ℂ × Y} (h : ContMDiffAt 𝓘(ℝ, ℂ × Y) p1I3 ∞ f κ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ × Y).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun p : (ℂ × Y) × S2 => p1Mob (f p.1) p.2) (κ, y) :=
  p1bv_cmdAt_mob (I := 𝓘(ℝ, ℂ × Y).prod 𝓘(ℝ, E2)) (f := fun p : (ℂ × Y) × S2 => f p.1)
    (ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ × Y)) (g := f) (f := Prod.fst) (κ, y) h contMDiffAt_fst)
    contMDiffAt_snd

include H in
/-- **The cut-offs near the centre.** -/
theorem p1buc12_cut {S : ℝ} (hS : 399 / 400 + 1 / 1600 ≤ p1nnHs S) :
    ∃ ε > 0, ∀ᶠ q in 𝓝 ((0 : ℂ), ((0 : ℂ), AB)), ∀ a : ℂ × ℂ, ‖a‖ < ε → ‖q.1‖ < 1 / 2 →
      ‖q.2.1‖ < 1 / 2 → P1bucCut (p1bxTh S) (p1nsCut (-1 / 4) (1 / 4))
        (p1bxMd (p1ttCf K1 K2 Dp q)) (p1bxMd (p1ttCg K1 K2 Dm q))
        (p1bxMd (p1ttCg L1 L2 Em (p1ccSw q))) (p1bxMd (p1ttCf L1 L2 Ep (p1ccSw q))) a
        (q.1, q.2.1) := by
  obtain ⟨o1, cf, cg⟩ := p1tt_families H.co1.k1_smooth H.co1.k2_smooth H.co1.dp_smooth
    H.co1.dm_smooth
  obtain ⟨o2, cf', cg'⟩ := p1tt_families H.co2.k1_smooth H.co2.k2_smooth H.co2.dp_smooth
    H.co2.dm_smooth
  have m1 := H.la1 _ H.mem
  have m2 := H.la2 _ H.mem
  obtain ⟨S₁, hS₁, e₁⟩ := p1bx17_maps (D := fun κ => p1bxMd (p1ttCf K1 K2 Dp κ)) o1
    (fun κ hκ y => p1buc12_sm (cf κ hκ) y) (fun _ _ _ => rfl) m1 (p1tt_cf_zero_at rfl) (S + 1)
  obtain ⟨S₂, hS₂, e₂⟩ := p1bx17_maps (D := fun κ => p1bxMd (p1ttCg K1 K2 Dm κ)) o1
    (fun κ hκ y => p1buc12_sm (cg κ hκ) y) (fun _ _ _ => rfl) m1 (H.base_B H.mem rfl _) (S + 1)
  obtain ⟨S₃, hS₃, e₃⟩ := p1bx17_maps (D := fun κ => p1bxMd (p1ttCf L1 L2 Ep κ)) o2
    (fun κ hκ y => p1buc12_sm (cf' κ hκ) y) (fun _ _ _ => rfl) m2 (p1tt_cf_zero_at rfl) (S + 1)
  obtain ⟨S₄, hS₄, e₄⟩ := p1bx17_maps (D := fun κ => p1bxMd (p1ttCg L1 L2 Em κ)) o2
    (fun κ hκ y => p1buc12_sm (cg' κ hκ) y) (fun _ _ _ => rfl) m2
    (H.base_C H.mem (by rw [show ((0 : ℂ), ((0 : ℂ), AB)).1 = 0 from rfl, sdnl_cZ_zero, zero_mul])
      _) (S + 1)
  set S' := max (max S₁ S₂) (max S₃ S₄) with hS'
  have k1 : p1nnHs S₁ ≤ p1nnHs S' := p1nnHs_mono' ((le_max_left _ _).trans (le_max_left _ _))
  have k2 : p1nnHs S₂ ≤ p1nnHs S' := p1nnHs_mono' ((le_max_right _ _).trans (le_max_left _ _))
  have k3 : p1nnHs S₃ ≤ p1nnHs S' := p1nnHs_mono' ((le_max_left _ _).trans (le_max_right _ _))
  have k4 : p1nnHs S₄ ≤ p1nnHs S' := p1nnHs_mono' ((le_max_right _ _).trans (le_max_right _ _))
  have k5 : p1nnHs (S + 1) ≤ p1nnHs S' :=
    p1nnHs_mono' (hS₁.trans ((le_max_left _ _).trans (le_max_left _ _)))
  obtain ⟨ε, hε, hb⟩ := p1bx17_small_b S'
  have sw := p1ccSw_contDiff.continuous.continuousAt (x := ((0 : ℂ), ((0 : ℂ), AB)))
  have n1 : ∀ᶠ q : ℂ × p1ccPar in 𝓝 ((0 : ℂ), ((0 : ℂ), AB)), ‖q.1‖ < ε :=
    continuous_fst.continuousAt.norm.eventually (gt_mem_nhds (by change ‖(0 : ℂ)‖ < ε; rw [norm_zero]; exact hε))
  have n2 : ∀ᶠ q : ℂ × p1ccPar in 𝓝 ((0 : ℂ), ((0 : ℂ), AB)), ‖q.2.1‖ < ε :=
    (continuous_fst.comp continuous_snd).continuousAt.norm.eventually
      (gt_mem_nhds (by change ‖(0 : ℂ)‖ < ε; rw [norm_zero]; exact hε))
  refine ⟨min ε (1 / 2), lt_min hε (by norm_num), ?_⟩
  filter_upwards [e₁, e₂, sw.eventually e₃, sw.eventually e₄, n1, n2] with q q1 q2 q3 q4 q5 q6 a ha
    l1 l2
  have low : ∀ z, p1bxTh S z ≠ 1 → p1nsHt z ≤ p1nnHs (S + 1) := fun z hz => by
    by_contra hh
    exact hz (p1bxTh_one (not_le.1 hh).le)
  obtain ⟨ha1, ha1'⟩ := lt_min_iff.1 ((norm_fst_le a).trans_lt ha)
  obtain ⟨ha2, ha2'⟩ := lt_min_iff.1 ((norm_snd_le a).trans_lt ha)
  have P1 : ∀ {b : ℂ}, ‖b‖ < ε → ‖b‖ < 1 / 2 → ∀ z, p1nsHt z ≤ p1nnHs S' →
      (b = 0 ∨ zyB b z = 1) ∧ (b = 0 ∨ zyB b (t4kI b z) = 0) := fun {b} h1 h2 z hz => by
    by_cases h0 : b = 0
    · exact ⟨Or.inl h0, Or.inl h0⟩
    · have := hb b ⟨h0, h2⟩ h1
      exact ⟨Or.inr (this.1 z hz), Or.inr (this.2 z hz)⟩
  exact ⟨fun z hz => hS.trans (not_lt.1 fun hc => hz (p1bxTh_zero hc.le)),
    fun z hz => p1nsCut_eq_one (by norm_num) hz, fun z hz => p1nsCut_eq_zero (by norm_num) hz,
    fun z hz => P1 q5 l1 z ((low z hz).trans k5), fun z hz => P1 q6 l2 z ((low z hz).trans k5),
    fun z hz => (P1 ha1 ha1' _ ((q1 z (low z hz)).trans k1)).1,
    fun z hz => (P1 ha1 ha1' _ ((q2 z (low z hz)).trans k2)).2,
    fun z hz => (P1 ha2 ha2' _ ((q3 z (low z hz)).trans k3)).1,
    fun z hz => (P1 ha2 ha2' _ ((q4 z (low z hz)).trans k4)).2⟩

end Near

end GWMemoir
