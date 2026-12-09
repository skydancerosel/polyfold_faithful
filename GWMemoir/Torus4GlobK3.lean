import GWMemoir.Torus4GlobK2

/-!
# The transfers between the nodal and the sphere atlas, III: from a neck to a disc of `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56)
and §3.1 (p. 66).

The converse of `GWMemoir.Torus4GlobK2`: a neck representative `β(s)(F(σ(s + s₀, t)) - c₀)`,
`σ` the polar coordinates of `σ₋₁`, read in a disc chart `(z, ε)` of `S²`, against a smooth `κ`
carried by the neck region `|σ₋₁| < e^{-2πs₀}` and vanishing near `e₂`.  On the two angular
pieces `a` the change of charts is `p ↦ -log(c_a · σ₋₁(discPt p))/2π - (s₀, -½)` (as
`GWMemoir.GlueDataNodes.fDn`):

* `t4kkKn`, `t4kkUn`, `t4kkFn`, `t4kkGn`: the compact set, the open set, the change of charts
  and its left inverse;
* `t4kk_exists_Dn`: the `ChartChange`;
* `t4kkCn`: the coefficient `β_disc · κ · τ_a(w) / β(s(w))`, smooth (`t4kk_contDiff_Cn`) with
  support in `t4kkKn` (`t4kk_tsupport_Cn`);
* **`t4kk_discFromNeck`**: `c · (f ∘ ψ) = β_disc · κ · τ_a(w) · (F - c₀)` on the disc, for every
  `f = β(s) (F(σ(s + s₀, t - θ_a)) - c₀)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section NeckSource

variable (z : S2) (ε s₀ : ℝ) (a : Fin 2)

/-- The holomorphic coordinate `σ₋₁(discPt p)` of a disc point. -/
def t4kkW (p : ℝ × ℝ) : ℂ := t4kkH (sphere3.discPt z ε p)

/-- The compact set of the piece `a` from the neck to the disc `(z, ε)`. -/
def t4kkKn (κ : S2 → ℝ) : Set (ℝ × ℝ) :=
  closedDisc ∩ sphere3.discPt z ε ⁻¹' (tsupport κ ∩ t4kkH ⁻¹' secT a)

/-- The open set where the piece is defined. -/
def t4kkUn : Set (ℝ × ℝ) :=
  sphere3.discPt z ε ⁻¹'
    (t4kkH.source ∩ t4kkH ⁻¹' ((fun ζ => cSgn a * ζ) ⁻¹' Complex.slitPlane))

/-- The change from the disc to the neck (rotated by `θ_a`). -/
def t4kkFn (p : ℝ × ℝ) : ℝ × ℝ := logE (cSgn a * t4kkW z ε p) + (-s₀, 1 / 2)

/-- Its inverse: the disc coordinates of `σ(s + s₀, t - θ_a)`. -/
def t4kkGn (y : ℝ × ℝ) : ℝ × ℝ :=
  placeInv (X := sphere3) z ε (extChartAt 𝓘(ℝ, E2) z (t4kkP s₀ (-thetaN a) y))

/-- The coefficient `β_disc · κ · τ_a(w) / β(s(w) - s₀)`. -/
def t4kkCn (κ : S2 → ℝ) (p : ℝ × ℝ) : ℝ :=
  discCut p * κ (sphere3.discPt z ε p) *
    (tauAng a (t4kkW z ε p) / Real.smoothTransition (lamN s₀ (t4kkW z ε p)))

/-- The support condition on `κ`: in the chart, off `e₂`, inside the neck region. -/
def T4kkNeckSupp (s₀ : ℝ) (κ : S2 → ℝ) : Prop :=
  ∀ y ∈ tsupport κ, y ∈ t4kkH.source ∧ t4kkH y ≠ 0 ∧ ‖t4kkH y‖ < Real.exp (-2 * Real.pi * s₀)

variable {z ε s₀ a}

lemma t4kkP_Fn {p : ℝ × ℝ} (hs : sphere3.discPt z ε p ∈ t4kkH.source) (hw : t4kkW z ε p ≠ 0) :
    t4kkP s₀ (-thetaN a) (t4kkFn z ε s₀ a p) = sphere3.discPt z ε p := by
  set ζ := cSgn a * t4kkW z ε p
  have hζ : ζ ≠ 0 := mul_ne_zero (cSgn_ne_zero a) hw
  have e : ((t4kkFn z ε s₀ a p).1 + s₀, (t4kkFn z ε s₀ a p).2 + -thetaN a) =
      ((logE ζ).1, (logE ζ).2 + 1 / 2 - thetaN a) := by
    simp only [t4kkFn, Prod.fst_add, Prod.snd_add]; ext <;> simp <;> ring
  rw [t4kkP, e, expPolar_theta, expPolar_logE hζ, ← mul_assoc, cSgn_mul_self, one_mul, t4kkW,
    t4kkH.left_inv hs]

lemma t4kkFn_fst (p : ℝ × ℝ) : (t4kkFn z ε s₀ a p).1 = lamN s₀ (t4kkW z ε p) := by
  simp only [t4kkFn, Prod.fst_add, logE, Complex.log_re, norm_cSgn_mul, lamN]
  ring

lemma t4kk_isOpen_Un : IsOpen (t4kkUn z ε a) :=
  (t4kkH.isOpen_inter_preimage (Complex.isOpen_slitPlane.preimage
    (continuous_const.mul continuous_id))).preimage (continuous_discPt sphere3_chartsOnto _ _)

lemma t4kk_isClosed_Kn_aux {κ : S2 → ℝ} (hκ : T4kkNeckSupp s₀ κ) :
    IsClosed (tsupport κ ∩ t4kkH ⁻¹' secT a) :=
  ContinuousOn.preimage_isClosed_of_isClosed (t4kkH.continuousOn.mono fun y hy => (hκ y hy).1)
    (isClosed_tsupport _) (isClosed_secT a)

lemma t4kk_isCompact_Kn {κ : S2 → ℝ} (hκ : T4kkNeckSupp s₀ κ) :
    IsCompact (t4kkKn z ε a κ) :=
  isCompact_closedDisc.inter_right
    ((t4kk_isClosed_Kn_aux (a := a) hκ).preimage (continuous_discPt sphere3_chartsOnto _ _))

lemma t4kk_Kn_sub_Un {κ : S2 → ℝ} (hκ : T4kkNeckSupp s₀ κ) : t4kkKn z ε a κ ⊆ t4kkUn z ε a := by
  rintro p ⟨-, hs, ha⟩
  obtain ⟨hsrc, hne, -⟩ := hκ _ hs
  exact ⟨hsrc, slit_of_mem_secT ha hne⟩

lemma t4kk_contDiffAt_W {p : ℝ × ℝ} (hp : sphere3.discPt z ε p ∈ t4kkH.source) :
    ContDiffAt ℝ ∞ (t4kkW z ε) p :=
  contMDiffAt_iff_contDiffAt.1 ((t4kkH_contMDiffAt hp).comp p
    ((contMDiff_discPt sphere3_chartsOnto z ε) p))

lemma t4kk_contDiffAt_Fn {p : ℝ × ℝ} (hp : p ∈ t4kkUn z ε a) :
    ContDiffAt ℝ ∞ (t4kkFn z ε s₀ a) p :=
  ((contDiffAt_logE hp.2).comp p (contDiffAt_const.mul (t4kk_contDiffAt_W hp.1))).add
    contDiffAt_const

lemma t4kk_Gn_Fn (hε : ε ≠ 0) {p : ℝ × ℝ} (hp : p ∈ t4kkUn z ε a) :
    t4kkGn z ε s₀ a (t4kkFn z ε s₀ a p) = p := by
  have h2 : cSgn a * t4kkW z ε p ∈ Complex.slitPlane := hp.2
  have hw : t4kkW z ε p ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero h2)
  have e := extChartAt_discPt (X := sphere3) sphere3_chartsOnto z ε p
  rw [t4kkGn, t4kkP_Fn hp.1 hw]
  erw [e]
  exact placeInv_place (X := sphere3) z hε p

lemma t4kk_differentiableAt_Gn {p : ℝ × ℝ} (hp : p ∈ t4kkUn z ε a) :
    DifferentiableAt ℝ (t4kkGn z ε s₀ a) (t4kkFn z ε s₀ a p) := by
  have h2 : cSgn a * t4kkW z ε p ∈ Complex.slitPlane := hp.2
  have hw : t4kkW z ε p ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero h2)
  set y := t4kkFn z ε s₀ a p
  have hs : t4kkP s₀ (-thetaN a) y ∈ (extChartAt 𝓘(ℝ, E2) z).source := by
    rw [t4kkP_Fn hp.1 hw]; exact discPt_mem_source sphere3_chartsOnto _ _ _
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z)
      (t4kkP s₀ (-thetaN a) y) :=
    contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E2)])
  have h3 := contMDiffAt_iff_contDiffAt.1 (h1.comp y (t4kkP_contMDiff s₀ (-thetaN a) y))
  exact ((contDiff_placeInv (X := sphere3) z ε).contDiffAt.comp y h3).differentiableAt (by simp)

lemma t4kk_mapsTo_Fn : MapsTo (t4kkFn z ε s₀ a) (t4kkUn z ε a) openStrip := fun p hp => by
  refine ⟨mem_univ _, ?_⟩
  have : (logE (cSgn a * t4kkW z ε p)).2 + 1 / 2 ∈ Ioo (0 : ℝ) 1 := logE_snd_mem hp.2
  simpa [t4kkFn] using this

/-- **The change of charts from the disc `(z, ε)` of `S²` to the neck, piece `a`.** -/
theorem t4kk_exists_Dn (hε : ε ≠ 0) {κ : S2 → ℝ} (hκ : T4kkNeckSupp s₀ κ) :
    ∃ D : ChartChange, D.K = t4kkKn z ε a κ ∧ ∀ p ∈ D.K, D.ψ p = t4kkFn z ε s₀ a p := by
  obtain ⟨D, hK, hψ⟩ := exists_chartChange_of_leftInv (t4kk_isCompact_Kn hκ)
    (fun p hp => closedDisc_sub hp.1) t4kk_isOpen_Un (t4kk_Kn_sub_Un hκ)
    (fun p hp => (t4kk_contDiffAt_Fn hp).contDiffWithinAt)
    (fun p hp => t4kk_Gn_Fn hε hp) (fun p hp => t4kk_differentiableAt_Gn
      (t4kk_Kn_sub_Un hκ hp)) (t4kk_mapsTo_Fn.mono_left (t4kk_Kn_sub_Un hκ))
  exact ⟨D, hK, fun p hp => hψ p (hK ▸ hp)⟩

lemma t4kk_mem_Kn_of_ne {κ : S2 → ℝ} {p : ℝ × ℝ}
    (h : discCut p * κ (sphere3.discPt z ε p) * tauAng a (t4kkW z ε p) ≠ 0) :
    p ∈ t4kkKn z ε a κ := by
  obtain ⟨h12, h3⟩ := mul_ne_zero_iff.1 h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h12
  exact ⟨discD_sub_closedDisc (discD_of_discCut_ne h1), subset_tsupport _ h2,
    mem_secT_of_tauW_ne h3⟩

lemma t4kk_contDiff_Cn (κ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hκ : T4kkNeckSupp s₀ κ) :
    ContDiff ℝ ∞ (t4kkCn z ε s₀ a κ) := by
  set y := sphere3.discPt z ε
  set V : Set (ℝ × ℝ) := y ⁻¹' (t4kkH.source ∩
    t4kkH ⁻¹' {ζ | ζ ≠ 0 ∧ ‖ζ‖ < Real.exp (-2 * Real.pi * s₀)})
  have hVo : IsOpen V := (t4kkH.isOpen_inter_preimage (isOpen_ne.inter
    (isOpen_lt continuous_norm continuous_const))).preimage
      (continuous_discPt sphere3_chartsOnto _ _)
  set W : Set (ℝ × ℝ) := (y ⁻¹' tsupport κ)ᶜ
  have hWo : IsOpen W :=
    ((isClosed_tsupport _).preimage (continuous_discPt sphere3_chartsOnto _ _)).isOpen_compl
  refine contDiff_of_open_cover hVo hWo (fun p => ?_) ?_ ?_
  · by_cases hp : p ∈ W
    · exact Or.inr hp
    · left
      rw [mem_compl_iff, not_not] at hp
      obtain ⟨h1, h2, h3⟩ := hκ _ hp
      exact ⟨h1, h2, h3⟩
  · intro p hp
    obtain ⟨hsrc, hne, hlt⟩ := hp
    have hw := t4kk_contDiffAt_W hsrc
    have hpos := lamN_pos hne hlt
    refine ContDiffAt.contDiffWithinAt ?_
    have hden : ContDiffAt ℝ ∞
        (fun p => Real.smoothTransition (lamN s₀ (t4kkW z ε p))) p :=
      Real.smoothTransition.contDiff.contDiffAt.comp p
        ((contDiffAt_lamN s₀ (ζ := t4kkW z ε p) hne).comp p hw)
    have htau : ContDiffAt ℝ ∞ (fun p => tauAng a (t4kkW z ε p)) p :=
      (contDiffAt_tauW a (ζ := t4kkW z ε p) hne).comp p hw
    exact (contDiff_discCut.contDiffAt.mul
      (contDiff_comp_discPt sphere3_chartsOnto κ z ε).contDiffAt).mul
        (htau.div hden (Real.smoothTransition.pos_of_pos hpos).ne')
  · intro p hp
    simp [t4kkCn, y, image_eq_zero_of_notMem_tsupport hp]

lemma t4kk_tsupport_Cn {κ : S2 → ℝ} (hκ : T4kkNeckSupp s₀ κ) :
    tsupport (t4kkCn z ε s₀ a κ) ⊆ t4kkKn z ε a κ := by
  refine closure_minimal (fun p hp => t4kk_mem_Kn_of_ne ?_) (t4kk_isCompact_Kn hκ).isClosed
  intro h
  apply hp
  rcases mul_eq_zero.1 h with h' | h'
  · simp [t4kkCn, h']
  · simp [t4kkCn, h']

lemma t4kk_Cn_mul {κ : S2 → ℝ} (hκ : T4kkNeckSupp s₀ κ) {D : ChartChange}
    (hDK : D.K = t4kkKn z ε a κ) (hDψ : ∀ p ∈ D.K, D.ψ p = t4kkFn z ε s₀ a p) (p : ℝ × ℝ) :
    t4kkCn z ε s₀ a κ p * Real.smoothTransition (D.ψ p).1 =
      discCut p * κ (sphere3.discPt z ε p) * tauAng a (t4kkW z ε p) := by
  by_cases h : discCut p * κ (sphere3.discPt z ε p) * tauAng a (t4kkW z ε p) = 0
  · rw [h]
    rcases mul_eq_zero.1 h with h' | h'
    · simp [t4kkCn, h']
    · simp [t4kkCn, h']
  · have hK := t4kk_mem_Kn_of_ne h
    obtain ⟨-, hne, hlt⟩ := hκ _ hK.2.1
    have hpos : 0 < Real.smoothTransition (lamN s₀ (t4kkW z ε p)) :=
      Real.smoothTransition.pos_of_pos (lamN_pos hne hlt)
    rw [hDψ p (hDK ▸ hK), t4kkFn_fst, t4kkCn, mul_assoc, div_mul_cancel₀ _ hpos.ne']

/-- **A disc piece from a neck**: for a smooth `κ` carried by the neck region off `e₂`, a change
of charts `D` and a smooth coefficient `c` supported in `D.K` with
`c · (f ∘ ψ) = β_disc · κ · τ_a(w) · (F - c₀)` on the disc `(z, ε)`, `w = σ₋₁(discPt)`, for
every `f = β(s) (F(σ₋₁⁻¹(e^{-2π(s + s₀ + i(t - θ_a))})) - c₀)`. -/
theorem t4kk_discFromNeck (hε : ε ≠ 0) (s₀ : ℝ) (a : Fin 2)
    {κ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯} (hκ : T4kkNeckSupp s₀ κ) :
    ∃ D : ChartChange, ∃ c : ℝ × ℝ → ℝ, ∃ (_ : ContDiff ℝ ∞ c) (_ : tsupport c ⊆ D.K),
      ∀ (F : S2 → ℝ) (c₀ : ℝ) (f : ℝ × ℝ → ℝ),
        f =ᵐ[cyl] (fun x => Real.smoothTransition x.1 * (F (t4kkP s₀ (-thetaN a) x) - c₀)) →
        (fun p => c p * f (D.ψ p)) =ᵐ[cyl] fun p => discCut p * κ (sphere3.discPt z ε p) *
          tauAng a (t4kkW z ε p) * (F (sphere3.discPt z ε p) - c₀) := by
  obtain ⟨D, hDK, hDψ⟩ := t4kk_exists_Dn (z := z) (s₀ := s₀) (a := a) hε hκ
  have hs : tsupport (t4kkCn z ε s₀ a κ) ⊆ D.K := hDK ▸ t4kk_tsupport_Cn hκ
  refine ⟨D, t4kkCn z ε s₀ a κ, t4kk_contDiff_Cn κ hκ, hs, fun F c₀ f hf => ?_⟩
  refine (D.comp_congr hs hf).trans (Eventually.of_forall fun p => ?_)
  by_cases hK : p ∈ D.K
  · have hK' : p ∈ t4kkKn z ε a κ := hDK ▸ hK
    have hU := t4kk_Kn_sub_Un hκ hK'
    have h2 : cSgn a * t4kkW z ε p ∈ Complex.slitPlane := hU.2
    have hw : t4kkW z ε p ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero h2)
    change t4kkCn z ε s₀ a κ p * (Real.smoothTransition (D.ψ p).1 *
      (F (t4kkP s₀ (-thetaN a) (D.ψ p)) - c₀)) = _
    rw [← mul_assoc, t4kk_Cn_mul hκ hDK hDψ, hDψ p hK, t4kkP_Fn hU.1 hw]
  · have h0 : discCut p * κ (sphere3.discPt z ε p) * tauAng a (t4kkW z ε p) = 0 := by
      by_contra h; exact hK (hDK ▸ t4kk_mem_Kn_of_ne h)
    change t4kkCn z ε s₀ a κ p * _ = discCut p * κ (sphere3.discPt z ε p) *
      tauAng a (t4kkW z ε p) * (F (sphere3.discPt z ε p) - c₀)
    rw [ChartChange.eq_zero_off hs hK, h0, zero_mul, zero_mul]

end NeckSource

end GWMemoir
