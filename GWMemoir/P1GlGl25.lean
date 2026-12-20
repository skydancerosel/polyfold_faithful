import GWMemoir.P1GlGl24

/-!
# The model at a smooth centre: the point `y♯` near a non-degenerate solution

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemmas 3.14–3.17
(pp. 72–75) and Theorem 1.12 (p. 9), for genus `0`, three marked points and `Q = S²`.

For the inverse of the one-node chart into the model at a smooth centre `C`, the gluing parameter
is read from the point `y♯` where `ex(u, ξ_v)` takes a given value `t`.  In the chart at the
centre `z` of a disc `i` of the atlas of `u`, with the chart at `u(z)` on the target, this is
`W_v(x) = τ`, `τ = ψ_{u z}(t)` (`GWMemoir.P1GlGl24`).  Near a solution `x₀` at `v₀` with
`DW_{v₀}(x₀)` injective:

* **`p1g25_exists_sharp`**: there are an open `O ∋ v₀`, `e > 0` and `g : C.W → ℝ²` with
  `g(v₀) = x₀`, `W_v(g v) = τ` and `g v ∈ closedBall x₀ e` for `v ∈ O`, the solution unique in
  `closedBall x₀ e`, `g` continuous on `O`, and `g` sc-smooth on `O`;
* `p1g25_exists_sharp_witness`: at the centre `u = id`, `v₀ = 0` and the chart point of the
  centre of a disc, all hypotheses hold.

The sc-smoothness is `p1g21_sharp_isScSmooth` with the canonical strip coordinates
`q = placeInv` (the moving point is `ψ_z⁻¹ λ`) and a dummy parameter `π ∈ ℝ`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold
open GWMemoir.Neck (famDom)

noncomputable section

namespace GWMemoir

section Sharp

variable {C : P1ggCentre} (i : Fin C.A.nd)

/-- `v ↦ (0, v)`. -/
def p1g25In : ScOperator C.W ((ScBanach.const ℝ).prod C.W) where
  lvl m := (0 : C.W m →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (C.W m))
  incl_comm _ _ := rfl

/-- The canonical strip coordinates of the disc `i`. -/
abbrev p1g25Q : E2 → ℝ × ℝ := placeInv (X := sphere3) (C.A.center i) (C.A.ε i)

/-- **The moving evaluation at the canonical strip coordinates is the reading of the section.** -/
lemma p1g25_rd_eq (l : E2) (v : C.W 0) :
    p1g20Rd C i (p1g25Q i) 0 ((l, v) : ((ScBanach.const E2).prod C.W) 0) = p1g23Rd C i v l := by
  have hε := (C.A.ε_pos i).ne'
  change p1nzRd C.u (C.A.center i) (p1g20Sec C v)
      (sphere3.place (C.A.center i) (C.A.ε i) (p1g25Q i (0 + l))) = _
  rw [zero_add, place_placeInv _ hε]
  rfl

/-- The equation `Φ(π, λ, w) = s2E (u z) (U λ, w) − τ`. -/
def p1g25Phi (τ : E2) (w : ℝ × E2 × E2) : E2 :=
  s2E (C.u (C.A.center i)) (S2DegLin.s2U C.u (C.A.center i) w.2.1, w.2.2) - τ

/-- Its domain. -/
def p1g25Dom : Set (ℝ × E2 × E2) :=
  {w | w.2.1 ∈ S2DegLin.s2UDom C.u (C.A.center i) ∧
    (S2DegLin.s2U C.u (C.A.center i) w.2.1, w.2.2) ∈ s2Dom (C.u (C.A.center i))}

lemma p1g25_contDiffOn_pair : ContDiffOn ℝ ∞
    (fun w : ℝ × E2 × E2 => (S2DegLin.s2U C.u (C.A.center i) w.2.1, w.2.2))
    {w | w.2.1 ∈ S2DegLin.s2UDom C.u (C.A.center i)} :=
  ((S2DegLin.contDiffOn_s2U C.hu _).comp (contDiff_fst.comp contDiff_snd).contDiffOn
    fun _ hw => hw).prodMk (contDiff_snd.comp contDiff_snd).contDiffOn

lemma isOpen_p1g25Dom : IsOpen (p1g25Dom i) := by
  have h1 : IsOpen {w : ℝ × E2 × E2 | w.2.1 ∈ S2DegLin.s2UDom C.u (C.A.center i)} :=
    (S2DegLin.isOpen_s2UDom C.hu.continuous _).preimage (continuous_fst.comp continuous_snd)
  exact (p1g25_contDiffOn_pair i).continuousOn.isOpen_inter_preimage h1 (isOpen_s2Dom _)

lemma contDiffOn_p1g25Phi (τ : E2) : ContDiffOn ℝ ∞ (p1g25Phi i τ) (p1g25Dom i) :=
  ((contDiffOn_s2E _).comp ((p1g25_contDiffOn_pair i).mono fun _ hw => hw.1)
    fun _ hw => hw.2).sub contDiffOn_const

lemma p1g25_Fq_eq (τ : E2) (p : ((ScBanach.const ℝ).prod C.W) 0) (l : E2) :
    p1nsiFq (p1g20Rd C i (p1g25Q i) 0) (p1g25Phi i τ) (p, l) = p1g24W i p.2 l - τ := by
  change p1g25Phi i τ (p.1, l, p1g20Rd C i (p1g25Q i) 0 (l, p.2)) = _
  rw [p1g25_rd_eq]
  rfl

/-- An operator close to an invertible operator of `ℝ²` is injective. -/
lemma p1g25_inj_of_near {L : E2 ≃L[ℝ] E2} {A : E2 →L[ℝ] E2}
    (h : ‖A - (L : E2 →L[ℝ] E2)‖ < p1g22K L) : Injective A := by
  set n : ℝ := ‖(L.symm : E2 →L[ℝ] E2)‖ with hn
  have hK : p1g22K L = n⁻¹ / 2 := rfl
  have hn0 : 0 ≤ n := norm_nonneg _
  intro a b hab
  set y := a - b
  have hy : A y = 0 := by rw [map_sub, hab, sub_self]
  have h1 : ‖y‖ ≤ n * ‖L y‖ := by
    have := (L.symm : E2 →L[ℝ] E2).le_opNorm (L y)
    rwa [ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] at this
  have h2 : ‖L y‖ = ‖(A - (L : E2 →L[ℝ] E2)) y‖ := by
    rw [ContinuousLinearMap.sub_apply, hy, zero_sub, norm_neg]; rfl
  have h3 : ‖(A - (L : E2 →L[ℝ] E2)) y‖ ≤ ‖A - (L : E2 →L[ℝ] E2)‖ * ‖y‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have h4 : n * ‖A - (L : E2 →L[ℝ] E2)‖ ≤ 1 / 2 := by
    rcases hn0.lt_or_eq with hpos | hzero
    · calc n * ‖A - (L : E2 →L[ℝ] E2)‖ ≤ n * (n⁻¹ / 2) := by
            rw [← hK]; exact mul_le_mul_of_nonneg_left h.le hn0
        _ = 1 / 2 := by field_simp
    · rw [← hzero, zero_mul]; norm_num
  have h5 : ‖y‖ ≤ 1 / 2 * ‖y‖ := by
    calc ‖y‖ ≤ n * (‖A - (L : E2 →L[ℝ] E2)‖ * ‖y‖) := h1.trans (by rw [h2]; gcongr)
      _ = (n * ‖A - (L : E2 →L[ℝ] E2)‖) * ‖y‖ := by ring
      _ ≤ 1 / 2 * ‖y‖ := by gcongr
  have h6 : ‖y‖ = 0 := le_antisymm (by linarith [norm_nonneg y]) (norm_nonneg y)
  exact sub_eq_zero.1 (norm_eq_zero.1 h6)

lemma p1g25_continuousAt_W {v : C.W 0} {x : E2} (h : p1g24Ok i v x) :
    ContinuousAt (fun p : C.W 0 × E2 => p1g24W i p.1 p.2) (v, x) :=
  ContinuousAt.comp (g := s2E (C.u (C.A.center i)))
    (differentiableAt_s2E _ h.2.2).continuousAt (p1g24_continuousAt_P i h)

/-- The parameters whose canonical strip coordinates lie within `ρ` of those of `x₀`. -/
def p1g25Lam (x₀ : E2) (ρ : ℝ) : Set E2 := p1g25Q i ⁻¹' ball (p1g25Q i x₀) ρ

lemma isOpen_p1g25Lam (x₀ : E2) (ρ : ℝ) : IsOpen (p1g25Lam i x₀ ρ) :=
  isOpen_ball.preimage (contDiff_placeInv _ _).continuous

/-- **A continuous solution of `W_v(g v) = τ` with injective derivatives is sc-smooth.** -/
theorem p1g25_isScSmooth {O : Set (C.W 0)} (hOo : IsOpen O) {x₀ : E2} {ρ : ℝ} (hρ : 0 < ρ)
    (hD : ball (p1g25Q i x₀) (2 * ρ) ⊆ discD) {g : C.W 0 → E2} (hgc : ContinuousOn g O)
    {τ : E2} (hgs : ∀ v ∈ O, p1g24Ok i v (g v) ∧ Injective (p1g24D i v (g v)) ∧
      g v ∈ p1g25Lam i x₀ ρ ∧ p1g24W i v (g v) = τ) :
    IsScSmooth (F := ScBanach.const E2) O g := by
  have hO'o : IsOpen {p : ((ScBanach.const ℝ).prod C.W) 0 | p.2 ∈ O} :=
    hOo.preimage continuous_snd
  have hg' : IsScSmooth (F := ScBanach.const E2) {p : ((ScBanach.const ℝ).prod C.W) 0 | p.2 ∈ O}
      (fun p => g p.2) := by
    refine p1g21_sharp_isScSmooth C i (P := ℝ) (isOpen_p1g25Lam i x₀ ρ) 0 (q := p1g25Q i)
      (contDiff_placeInv _ _).contDiffOn hρ (fun κ hκ => hκ) hD (isOpen_p1g25Dom i)
      (contDiffOn_p1g25Phi i τ) hO'o (hgc.comp continuous_snd.continuousOn fun _ hp => hp)
      (fun p hp => ?_) (fun p hp => ?_) (fun x hx => ?_)
    · obtain ⟨hok1, -, hΛ, -⟩ := hgs p.2 hp
      refine ⟨by change 0 + g p.2 ∈ p1g25Lam i x₀ ρ; rw [zero_add]; exact hΛ, ?_⟩
      change (p.1, g p.2, p1g20Rd C i (p1g25Q i) 0 (g p.2, p.2)) ∈ p1g25Dom i
      rw [p1g25_rd_eq]
      exact ⟨hok1.2.1, hok1.2.2⟩
    · rw [p1g25_Fq_eq, (hgs p.2 hp).2.2.2, sub_self]
    · have hxb : (((ScBanach.const ℝ).prod C.W).toBase 1 x).2 ∈ O := hx
      obtain ⟨hok1, hinj, -, -⟩ := hgs _ hxb
      refine ⟨p1g24D i _ (g (((ScBanach.const ℝ).prod C.W).toBase 1 x).2), ?_, hinj⟩
      have e1 : (fun y => p1nsiFq (p1g20Rd C i (p1g25Q i) 0) (p1g25Phi i τ)
          (((ScBanach.const ℝ).prod C.W).toBase 1 x, y)) =
          fun y => p1g24W i (((ScBanach.const ℝ).prod C.W).toBase 1 x).2 y - τ :=
        funext fun y => p1g25_Fq_eq i τ _ y
      rw [e1]
      exact (p1g24_hasFDerivAt i hok1).sub_const τ
  have hD0 := p1nsi_isScDomain hOo
  have h := IsScSmooth.comp hD0 (p1nsi_isScDomain hO'o) hg' ((p1g25In (C := C)).isScSmooth hD0)
    fun v hv => hv
  exact h

/-- **The point `y♯` near a non-degenerate solution, at a smooth centre.** -/
theorem p1g25_exists_sharp {v₀ : C.W 0} {x₀ : E2} (h : p1g24Ok i v₀ x₀)
    (hinj : Injective (p1g24D i v₀ x₀)) {τ : E2} (hτ : p1g24W i v₀ x₀ = τ) :
    ∃ (O : Set (C.W 0)) (e : ℝ) (g : C.W 0 → E2), IsOpen O ∧ v₀ ∈ O ∧ 0 < e ∧ g v₀ = x₀ ∧
      (∀ v ∈ O, g v ∈ closedBall x₀ e ∧ p1g24W i v (g v) = τ) ∧
      (∀ v ∈ O, ∀ x ∈ closedBall x₀ e, p1g24W i v x = τ → x = g v) ∧
      ContinuousOn g O ∧ IsScSmooth (F := ScBanach.const E2) O g := by
  obtain ⟨L, hLc⟩ : ∃ L : E2 ≃L[ℝ] E2, (L : E2 →L[ℝ] E2) = p1g24D i v₀ x₀ :=
    ⟨(LinearEquiv.ofInjectiveEndo (p1g24D i v₀ x₀).toLinearMap hinj).toContinuousLinearEquiv,
      by ext y; rfl⟩
  -- the strip coordinates
  have hq₀D : p1g25Q i x₀ ∈ discD := mem_discD_of_core (le_of_lt h.1)
  obtain ⟨ρ', hρ', hρD⟩ := Metric.isOpen_iff.1 isOpen_discD _ hq₀D
  have hρ : 0 < ρ' / 2 := by positivity
  have hD : ball (p1g25Q i x₀) (2 * (ρ' / 2)) ⊆ discD := by
    rw [mul_div_cancel₀ _ two_ne_zero]; exact hρD
  have hx₀Λ : x₀ ∈ p1g25Lam i x₀ (ρ' / 2) := mem_ball_self hρ
  -- eventually near `(v₀, x₀)`
  have hev2 : ∀ᶠ p : C.W 0 × E2 in 𝓝 (v₀, x₀),
      ‖p1g24D i p.1 p.2 - (L : E2 →L[ℝ] E2)‖ < p1g22K L := by
    have hc := p1g24_continuousAt_D i h
    rw [hLc]
    have := (hc.tendsto.sub_const (p1g24D i v₀ x₀)).norm
    rw [sub_self, norm_zero] at this
    exact this (Iio_mem_nhds (p1g22K_pos L))
  have hev3 : ∀ᶠ p : C.W 0 × E2 in 𝓝 (v₀, x₀), p.2 ∈ p1g25Lam i x₀ (ρ' / 2) :=
    continuous_snd.continuousAt.preimage_mem_nhds ((isOpen_p1g25Lam i x₀ _).mem_nhds hx₀Λ)
  have hev := (p1g24_eventually_ok i h).and (hev2.and hev3)
  rw [nhds_prod_eq] at hev
  obtain ⟨P₁, hP₁, Q₁, hQ₁, hPQ⟩ := eventually_prod_iff.1 hev
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hQ₁
  obtain ⟨e, he, her, κ, hκ, hH⟩ := p1g24_local_inv i h hinj hr₀
  have hcb : ∀ x ∈ closedBall x₀ e, Q₁ x := fun x hx =>
    hball x (closedBall_subset_ball her hx)
  -- `v ↦ W_v(x₀)` is continuous at `v₀`
  have hW0 : ContinuousAt (fun v : C.W 0 => p1g24W i v x₀) v₀ :=
    ContinuousAt.comp (g := fun p : C.W 0 × E2 => p1g24W i p.1 p.2)
      (f := fun v : C.W 0 => (v, x₀)) (p1g25_continuousAt_W i h)
      (continuous_id.prodMk continuous_const).continuousAt
  have hev4 : ∀ᶠ v in 𝓝 v₀, dist τ (p1g24W i v x₀) ≤ κ * e := by
    have := hW0.tendsto
    rw [hτ] at this
    filter_upwards [this (closedBall_mem_nhds τ (show 0 < κ * e by positivity))] with v hv
    rw [dist_comm]; exact mem_closedBall.1 hv
  obtain ⟨O, hOsub, hOo, hv₀O⟩ := _root_.mem_nhds_iff.1 (hH.and (hP₁.and hev4))
  have hok : ∀ v ∈ O, ∀ x ∈ closedBall x₀ e, p1g24Ok i v x ∧
      ‖p1g24D i v x - (L : E2 →L[ℝ] E2)‖ < p1g22K L ∧ x ∈ p1g25Lam i x₀ (ρ' / 2) :=
    fun v hv x hx => hPQ (hOsub hv).2.1 (hcb x hx)
  -- the solution
  have hex : ∀ v ∈ O, ∃ x ∈ closedBall x₀ e, p1g24W i v x = τ := fun v hv => by
    obtain ⟨-, hs⟩ := (hOsub hv).1
    obtain ⟨x, hx, hxe⟩ := hs (mem_closedBall.2 (hOsub hv).2.2)
    exact ⟨x, hx, hxe⟩
  obtain ⟨g, hgs⟩ : ∃ g : C.W 0 → E2, ∀ v ∈ O, g v ∈ closedBall x₀ e ∧ p1g24W i v (g v) = τ := by
    classical
    exact ⟨fun v => if hx : ∃ x ∈ closedBall x₀ e, p1g24W i v x = τ then hx.choose else x₀,
      fun v hv => by simp only [dif_pos (hex v hv)]; exact (hex v hv).choose_spec⟩
  have hgu : ∀ v ∈ O, ∀ x ∈ closedBall x₀ e, p1g24W i v x = τ → x = g v :=
    fun v hv x hx hxe => (hOsub hv).1.1 hx (hgs v hv).1 (hxe.trans (hgs v hv).2.symm)
  have hg0 : g v₀ = x₀ := (hgu v₀ hv₀O x₀ (mem_closedBall_self he.le) hτ).symm
  -- continuity
  have hgc : ContinuousOn g O := by
    refine p1nsi_continuousOn_of_unique (isCompact_closedBall x₀ e)
      (G := fun p : C.W 0 × E2 => p1g24W i p.1 p.2) ?_ (fun v hv => (hgs v hv).1)
      (fun v hv => (hgs v hv).2) hgu
    intro p hp
    exact (p1g25_continuousAt_W i (hok p.1 hp.1 p.2 hp.2).1).continuousWithinAt
  refine ⟨O, e, g, hOo, hv₀O, he, hg0, hgs, hgu, hgc, ?_⟩
  refine p1g25_isScSmooth i hOo hρ hD hgc (τ := τ) fun v hv => ?_
  obtain ⟨h1, h2, h3⟩ := hok v hv (g v) (hgs v hv).1
  exact ⟨h1, p1g25_inj_of_near h2, h3, (hgs v hv).2⟩

end Sharp

section Witness

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (i : Fin (p1ggcStd δ h0 hmono).A.nd)

/-- **Witness for `p1g25_exists_sharp`**: at the centre `u = id`, `v₀ = 0`, the chart point `x₀`
of the centre of a disc and `τ = W_0(x₀)`, all hypotheses hold. -/
theorem p1g25_exists_sharp_witness :
    ∃ (O : Set ((p1ggcStd δ h0 hmono).W 0)) (e : ℝ) (g : (p1ggcStd δ h0 hmono).W 0 → E2),
      IsOpen O ∧ 0 ∈ O ∧ 0 < e ∧ g 0 = p1g24X0 δ h0 hmono i ∧
      (∀ v ∈ O, g v ∈ closedBall (p1g24X0 δ h0 hmono i) e ∧
        p1g24W i v (g v) = p1g24W i 0 (p1g24X0 δ h0 hmono i)) ∧
      ContinuousOn g O ∧ IsScSmooth (F := ScBanach.const E2) O g := by
  obtain ⟨O, e, g, hOo, h0O, he, hg0, hgs, -, hgc, hgs'⟩ :=
    p1g25_exists_sharp i (p1g24_ok_std δ h0 hmono i)
      (by rw [p1g24_D_std]; exact injective_id) rfl
  exact ⟨O, e, g, hOo, h0O, he, hg0, hgs, hgc, hgs'⟩

end Witness

end GWMemoir
