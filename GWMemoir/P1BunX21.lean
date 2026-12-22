import GWMemoir.P1BunX20
import GWMemoir.P1TTa11

/-!
# Neck data for domain maps `z ↦ L(z + q)/(1 + rz)` with smooth coefficients

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4, Theorem 2.57 and
Proposition 2.59 (pp. 57–63).

The domain maps of the two spheres of a transition between nodal charts are, near the node, the
maps `GWMemoir.p1ttCf`, `GWMemoir.p1ttCg` of smooth coefficients `κ₁, κ₂, d₊, d₋` of a parameter
`P(q) = (a′, w)`.

* **`p1bx21_exists_neck`**: along any sc-smooth parameter map `P` into the domain of coefficients
  with `GWMemoir.P1ttCoef`, the neck data `GWMemoir.P1bxNeck` exist near a point over `a′ = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Neck.Trans257 GWMemoir.Comp51

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

section Gen

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- **The parameter of the shifted neck maps**: `(α_{h₁}(a′), w)`. -/
def p1bx21Kn (h₁ : ℝ) (p : ℂ × W) : ℂ × W := (h257_α h₁ p.1, p.2)

/-- **The neck data along a parameter map.**  Let `P : Q → ℂ × W` be sc-smooth on the open `V`
with `P(q₀) = (0, w₀)`, first component `a′ = aT`, and let `aS` be the gluing parameter with
`c(aS) = e^{2π(d₋ - d₊)} c(aT)`.  Then the maps `D = M(p1ttCf)`, `C = M(p1ttCg)` have neck data near
`q₀`. -/
theorem p1bx21_exists_neck {Q : ScBanach} {w₀ : W} {bf k1 k2 dp dm PA : ℂ × W → ℂ} {M : ℝ}
    {Vw : Set W} {N₀ : Set (ℂ × W)} (HC : P1ttCoef w₀ bf k1 k2 dp dm PA M Vw N₀) {V : Set (Q 0)}
    (hV : IsOpen V) {P : Q 0 → ℂ × W} (hP : IsScSmooth (F := ScBanach.const (ℂ × W)) V P)
    {q₀ : Q 0} (hq₀ : q₀ ∈ V) (hP₀ : P q₀ = ((0 : ℂ), w₀)) {aS aT : Q 0 → ℂ}
    (hT : ∀ q ∈ V, aT q = (P q).1) (hTh : ∀ q ∈ V, ‖aT q‖ < 1 / 2)
    (hz : ∀ q ∈ V, aS q = 0 ↔ aT q = 0)
    (hcb : ∀ q ∈ V, sdnl_cZ (aS q) =
      Complex.exp (2 * Real.pi * (dm (P q) - dp (P q))) * sdnl_cZ (aT q)) :
    ∃ (h₁ : ℝ) (G : Set (Q 0)) (B : Set (ℂ × W)) (N : ℕ)
      (Ψp Ψm : (ℂ × W) × (ℝ × ℝ) → ℝ × ℝ), IsOpen G ∧ q₀ ∈ G ∧ G ⊆ V ∧
      (∀ q ∈ G, P q ∈ p1ttLa k1 k2) ∧
      IsScSmooth (F := ScBanach.const (ℂ × W)) G (fun q => p1bx21Kn h₁ (P q)) ∧
      P1bxNeck G (fun q => p1bx21Kn h₁ (P q)) aS aT (fun q => p1bxMd (p1ttCf k1 k2 dp (P q)))
        (fun q => p1bxMd (p1ttCg k1 k2 dm (P q))) B N h₁ Ψp Ψm := by
  obtain ⟨Kv, hKv, hVK⟩ := HC.cpt
  have hM := HC.M_nonneg
  -- the data of Theorem 2.57
  obtain ⟨Cζ, hCζ0, hCζ⟩ := p1nc_lf_RP_bound ((isCompact_closedBall (0 : ℂ) 1).prod hKv)
    HC.k1_smooth HC.k2_smooth
  have hη := wide257_η_pos
  set h₁ := max (3 * M + 1) (1 + (Cζ + 1) / lift257_η) with hh₁d
  have hh₁ : 1 ≤ h₁ := le_max_of_le_left (by linarith)
  have hh0 : 0 ≤ h₁ := by linarith
  obtain ⟨ε, hε, H⟩ := HC.hyp h₁ (le_max_left _ _)
  have HD : germ257_NFGermDecay (p1ttData H) := by
    refine p1tt_nfGermDecay H hKv hVK hCζ0 hCζ hh₁ ?_
    have : (Cζ + 1) / lift257_η ≤ h₁ - 1 := by
      have := le_max_right (3 * M + 1) (1 + (Cζ + 1) / lift257_η); linarith
    rw [div_le_iff₀ hη] at this
    linarith
  obtain ⟨B, N, Ψp, Ψm, hB0, K⟩ := p1by_exists_neckL (germ257_nfGerm_of_decay hh₁ HD)
    (v₀ := w₀) HC.mem le_rfl
  have hερ : ε ≤ h257_ρ h₁ := H.ε_le
  have hVw : IsOpen Vw := H.isOpen_V
  -- the parameter set
  have hgs : ContDiffOn ℝ ∞ (p1bx21Kn (W := W) h₁) (tr257_dom ε Vw) :=
    ((h257_contDiffOn_α hh0).comp contDiffOn_fst fun p hp =>
      (show ‖p.1‖ < h257_ρ h₁ from lt_of_lt_of_le hp.1 hερ)).prodMk contDiffOn_snd
  have hdo : IsOpen (tr257_dom ε Vw) :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (hVw.preimage continuous_snd)
  set O : Set (ℂ × W) := tr257_dom ε Vw ∩ p1bx21Kn h₁ ⁻¹' B with hO
  have hOo : IsOpen O := hgs.continuousOn.isOpen_inter_preimage hdo K.mapP.isOpen
  have hO0 : ((0 : ℂ), w₀) ∈ O := by
    refine ⟨⟨by rw [norm_zero]; exact hε, HC.mem⟩, ?_⟩
    change (h257_α h₁ 0, w₀) ∈ B
    rw [h257_α_zero]; exact hB0
  set G : Set (Q 0) := V ∩ P ⁻¹' O with hG
  have hPc : ContinuousOn P V := (hP 0).continuousOn_base
  have hGo : IsOpen G := hPc.isOpen_inter_preimage hV hOo
  have hGd : IsScDomain Q G := (relOpen_of_isOpen hGo).isScDomain
  have hok : ∀ q ∈ G, _ := fun q hq => h257_ok_of_le hh0 (hq.2.1.1.le.trans hερ)
  have hAα : ∀ q ∈ G, ((h257_A h₁ (p1bx21Kn h₁ (P q)).1, (p1bx21Kn h₁ (P q)).2) : ℂ × W) = P q :=
    fun q hq => Prod.ext (h257_A_α hh0 (hok q hq)) rfl
  have hb : ∀ q ∈ G, bf (P q) = aS q := fun q hq => by
    refine p1pm_cZ_injective ?_
    rw [H.cb _ hq.2.1, hcb q hq.1, hT q hq.1]
  have hz' : ∀ q ∈ G, (p1bx21Kn h₁ (P q)).1 = 0 ↔ aS q = 0 := fun q hq => by
    rw [hz q hq.1, hT q hq.1]
    exact ⟨fun h0 => by_contra fun ha => h257_α_ne (hok q hq) ha h0,
      fun h0 => by change h257_α h₁ _ = 0; rw [h0, h257_α_zero]⟩
  have hFp : ∀ q ∈ G, (h257_shift (p1ttData H)).Fp (p1bx21Kn h₁ (P q)) = fun z =>
      p1ncLfNp k1 k2 dp (P q) (z + h₁) := fun q hq => by
    funext z
    exact congrArg (fun p => p1ncLfNp k1 k2 dp p (z + h₁)) (hAα q hq)
  have hFm : ∀ q ∈ G, (h257_shift (p1ttData H)).Fm (p1bx21Kn h₁ (P q)) = fun z =>
      p1ncLfNm k1 k2 dm (P q) (z - h₁) := fun q hq => by
    funext z
    exact congrArg (fun p => p1ncLfNm k1 k2 dm p (z - h₁)) (hAα q hq)
  have hsb : ∀ q ∈ G, (h257_shift (p1ttData H)).b (p1bx21Kn h₁ (P q)) = aS q := fun q hq =>
    (congrArg bf (hAα q hq)).trans (hb q hq)
  have hκB : ∀ q ∈ G, p1bx21Kn h₁ (P q) ∈ B := fun q hq => hq.2.2
  have hlen : ∀ q ∈ G, aS q ≠ 0 → glLength (p1bx21Kn h₁ (P q)).1 = glLength (aT q) - 2 * h₁ :=
    fun q hq ha => by
      rw [hT q hq.1]
      exact h257_len_α (hok q hq) fun h0 => ha ((hz q hq.1).2 ((hT q hq.1).trans h0))
  -- the main sphere, on the whole neck
  have hmain : ∀ q ∈ G, ∀ s t : ℝ, 0 < s → (aS q = 0 ∨ s < glLength (p1bx21Kn h₁ (P q)).1) →
      p1Mob (p1ttCf k1 k2 dp (P q)) (p1ng1Pt (s + h₁) t) =
        p1ng1Pt (p1neyRe ((h257_shift (p1ttData H)).Fp (p1bx21Kn h₁ (P q))) (s, t)).1
          (p1neyRe ((h257_shift (p1ttData H)).Fp (p1bx21Kn h₁ (P q))) (s, t)).2 :=
    fun q hq s t hs hsR => by
      rw [hFp q hq]
      refine p1tt_dom_neck H hq.2.1 hs (hsR.imp (fun h0 => ?_) id) t
      rw [← hT q hq.1]; exact (hz q hq.1).1 h0
  refine ⟨h₁, G, B, N, Ψp, Ψm, hGo, ⟨hq₀, by rw [mem_preimage, hP₀]; exact hO0⟩, inter_subset_left,
    fun q hq => p1tt_mem_La H hq.2.1, ?_,
    { one_le := hh₁
      maps := hκB
      mapP := K.mapP
      mapM := K.mapM
      dispP := K.dispP
      dispM := K.dispM
      lt_half := fun q hq => by rw [← hb q hq]; exact H.b_lt _ hq.2.1
      lt_half' := fun q hq => hTh q hq.1
      zero_iff := fun q hq => (hz q hq.1).symm
      len := fun q hq ha => ?_
      main := fun q hq s t hs hc => ?_
      ghost := fun q hq s t hs hc => ?_ }⟩
  · have h1 : IsScSmooth (E := ScBanach.const (ℂ × W)) (F := ScBanach.const (ℂ × W))
        (tr257_dom ε Vw) (p1bx21Kn h₁) :=
      isScSmooth_of_contDiffOn_const_finiteDim (h257_isScDomain_dom hVw) hgs
    exact IsScSmooth.comp hGd (h257_isScDomain_dom hVw) h1
      (IsScSmooth.of_subset hGd inter_subset_left hP) fun q hq => hq.2.1
  · have := K.len _ (hκB q hq) fun h0 => ha ((hz' q hq).1 h0)
    rwa [hsb q hq, hlen q hq ha] at this
  · have hc' : aS q = 0 ∨ (s < glLength (p1bx21Kn h₁ (P q)).1 ∧
        s < glLength (p1bx21Kn h₁ (P q)).1 / 2 + 1) := by
      by_cases ha : aS q = 0
      · exact Or.inl ha
      · right; rw [hlen q hq ha]; exact hc.resolve_left ha
    have e := hmain q hq s t hs (hc'.imp id And.left)
    rw [← K.eqP _ (hκB q hq) (s, t) hs (hc'.imp (hz' q hq).2 id)] at e
    exact e
  · have hc' : aS q = 0 ∨ (-glLength (p1bx21Kn h₁ (P q)).1 < s ∧
        -(glLength (p1bx21Kn h₁ (P q)).1 / 2 + 1) < s) := by
      by_cases ha : aS q = 0
      · exact Or.inl ha
      · right; rw [hlen q hq ha]; exact hc.resolve_left ha
    have e0 : zyPS (1 - (Ψm (p1bx21Kn h₁ (P q), (s, t))).1, -(Ψm (p1bx21Kn h₁ (P q), (s, t))).2) =
        p1ng1Pt (-(Ψm (p1bx21Kn h₁ (P q), (s, t))).1) (-(Ψm (p1bx21Kn h₁ (P q), (s, t))).2) :=
      congrArg zyPS (Prod.ext (by
        change 1 - (Ψm (p1bx21Kn h₁ (P q), (s, t))).1 = -(Ψm (p1bx21Kn h₁ (P q), (s, t))).1 + 1
        ring) rfl)
    rw [e0, K.eqM _ (hκB q hq) (s, t) hs (hc'.imp (hz' q hq).2 id)]
    change p1Mob (p1ttCg k1 k2 dm (P q)) (p1ng1Pt (h₁ - s) (-t)) = _
    by_cases ha : aS q = 0
    · have hP0 : (P q).1 = 0 := by rw [← hT q hq.1]; exact (hz q hq.1).1 ha
      have hk1 : k1 (P q) = 0 := by
        have : P q = ((0 : ℂ), (P q).2) := Prod.ext hP0 rfl
        rw [this]; exact H.k1_zero _ hq.2.1.2
      have e : p1neyRe ((h257_shift (p1ttData H)).Fm (p1bx21Kn h₁ (P q))) (s, t) =
          (s - h₁ + (dm (P q)).re, t + (dm (P q)).im) := by
        rw [hFm q hq]
        simp only [p1neyRe]
        rw [p1tt_Nm_zero H hq.2.1 hP0]
        simp
      rw [e, p1ng1Pt, p1nez_ep_eq, p1tt_cg_zero hP0 hk1, p1ng1Pt, p1nez_ep_eq, p1ncLfEp, p1ncLfEp,
        ← Complex.exp_add]
      congr 2
      have := Complex.re_add_im (dm (P q))
      push_cast
      linear_combination (2 * Real.pi : ℂ) * (-this)
    · have hκ0 : (p1bx21Kn h₁ (P q)).1 ≠ 0 := fun h0 => ha ((hz' q hq).1 h0)
      have hP0 : (P q).1 ≠ 0 := fun h0 => ha ((hz q hq.1).2 ((hT q hq.1).trans h0))
      have htw : glTwist (p1bx21Kn h₁ (P q)).1 = glTwist (P q).1 := h257_twist_α (hok q hq)
      have hl := hlen q hq ha
      rw [hT q hq.1] at hl
      have hs' := (hc'.resolve_left ha).1
      set R := glLength (p1bx21Kn h₁ (P q)).1 with hR
      set θ := glTwist (p1bx21Kn h₁ (P q)).1 with hθ
      have hzz : (((R + s : ℝ) : ℂ) + ((θ + t : ℝ) : ℂ) * Complex.I) ∈
          tr257_stripP (p1bx21Kn h₁ (P q)).1 :=
        ⟨by simp; linarith, Or.inr (by simp; linarith)⟩
      obtain ⟨k, hk⟩ := (h257_shift (p1ttData H)).compat _ (K.sub (hκB q hq)) hκ0 _ hzz
      have h1 := hmain q hq (R + s) (θ + t) (by linarith) (Or.inr (by linarith))
      have h2 : p1Mob (p1ttCf k1 k2 dp (P q))
          (nodeSaMfd_mob 0 (sdnl_cZ (P q).1) 1 0 (p1ng1Pt (h₁ - s) (-t))) =
          nodeSaMfd_mob 0 (sdnl_cZ (aS q)) 1 0
            (p1Mob (p1ttCg k1 k2 dm (P q)) (p1ng1Pt (h₁ - s) (-t))) := by
        rw [sdnl_cZ_eq hP0, sdnl_cZ_eq ha]
        refine p1tt_conj (p1tt_mem_La H hq.2.1) hP0 ha ?_ _
        rw [hcb q hq.1, hT q hq.1]
      rw [p1by_glue_pt hP0, show glLength (P q).1 - (h₁ - s) = R + s + h₁ by rw [hl]; ring,
        show glTwist (P q).1 - -t = θ + t by rw [htw]; ring, h1] at h2
      refine p1by_glue_inj ha (h2.symm.trans ?_)
      rw [p1by_glue_pt ha]
      rw [hsb q hq] at hk
      have ez : (((R + s : ℝ) : ℂ) + ((θ + t : ℝ) : ℂ) * Complex.I) - (R + θ * Complex.I) =
          ((s : ℂ) + (t : ℂ) * Complex.I) := by push_cast; ring
      rw [ez] at hk
      have hre := congrArg Complex.re hk
      have him := congrArg Complex.im hk
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
        Complex.add_im, Complex.sub_im, Complex.mul_im, mul_zero, mul_one,
        sub_self, add_zero, zero_add] at hre him
      simp only [p1neyRe]
      rw [hre, him, ← p1by_pt_add_int _ _ k]
      congr 1 <;> ring

end Gen

end GWMemoir
