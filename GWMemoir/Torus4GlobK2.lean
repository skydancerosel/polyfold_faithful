import GWMemoir.Torus4GlobK1

/-!
# The transfers between the nodal and the sphere atlas, II: from a disc of `S²` to a neck

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56)
and §3.1 (p. 66).

The neck representative of a section of `twoSpheres` at the node `ι(e₂)` is read in the polar
coordinates `(s, t) ↦ σ₋₁⁻¹(e^{-2π(s + s₀ + it)})` of the sphere carrying it.  For a section
`φ ξ` with `φ` vanishing near `e₂` it is carried by a compact piece `0 ≤ s ≤ S₁` of the
cylinder.  The passage from a disc chart `(z', ε')` of `S²` to the neck is the conformal
map `(s, t) ↦ σ₋₁⁻¹(e^{-2π(s + s₀ + i(t + θ_a))})` read in the disc, on the two angular pieces
`a` (`t4kkFd`, as `GWMemoir.GlueDataNodes.fDd`):

* `t4kkKd`, `t4kkUd`, `t4kkFd`, `t4kkGd`: the compact set, the open set, the change of charts
  and its left inverse `(s, t) = -log(c_a · σ₋₁(z))/2π - (s₀, -½)`;
* `t4kk_exists_Dd`: the `ChartChange`;
* `t4kkNd`, `t4kkCd`: the coefficient `cutT(t) τ_a(t + θ_a) β(s) ρ(σ) / β_disc(ψ)`, smooth
  (`t4kk_contDiff_Cd`) with support in `t4kkKd` (`t4kk_tsupport_Cd`);
* **`t4kk_neckPiece`**: `c · (f ∘ ψ) = cutT τ_a β ρ(σ) · F(σ)` for every disc representative
  `f = β_disc · (F ∘ discPt)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

section NeckTarget

variable (z' : S2) (ε' s₀ S₁ : ℝ) (a : Fin 2)

/-- The compact set of the piece `a` from the disc `(z', ε')` to the neck. -/
def t4kkKd (ρ : S2 → ℝ) : Set (ℝ × ℝ) :=
  (Icc 0 S₁ ×ˢ Icc (1 / 12 : ℝ) (11 / 12)) ∩ t4kkP s₀ (thetaN a) ⁻¹' tsupport ρ

/-- The open set where the piece is defined. -/
def t4kkUd : Set (ℝ × ℝ) :=
  (Prod.snd ⁻¹' Ioo (0 : ℝ) 1) ∩ t4kkP s₀ (thetaN a) ⁻¹' (extChartAt 𝓘(ℝ, E2) z').source

/-- The change from the neck (rotated by `θ_a`) to the disc `(z', ε')`. -/
def t4kkFd (y : ℝ × ℝ) : ℝ × ℝ :=
  placeInv (X := sphere3) z' ε' (extChartAt 𝓘(ℝ, E2) z' (t4kkP s₀ (thetaN a) y))

/-- Its left inverse. -/
def t4kkGd (p : ℝ × ℝ) : ℝ × ℝ :=
  logE (cSgn a * t4kkH (sphere3.discPt z' ε' p)) + (-s₀, 1 / 2)

/-- The numerator `cutT(t) τ_a(t + θ_a) β(s) ρ(σ(s + s₀, t + θ_a))`. -/
def t4kkNd (ρ : S2 → ℝ) (y : ℝ × ℝ) : ℝ :=
  cutT y.2 * tauT a (y.2 + thetaN a) * Real.smoothTransition y.1 * ρ (t4kkP s₀ (thetaN a) y)

/-- The coefficient of the piece. -/
def t4kkCd (ρ : S2 → ℝ) (y : ℝ × ℝ) : ℝ :=
  t4kkNd s₀ a ρ y / discCut (t4kkFd z' ε' s₀ a y)

variable {z' ε' s₀ S₁ a}

lemma t4kk_mem_Kd_of_ne {ρ : S2 → ℝ} (hfar : ∀ β (y : ℝ × ℝ), S₁ < y.1 → ρ (t4kkP s₀ β y) = 0)
    {y : ℝ × ℝ} (h : t4kkNd s₀ a ρ y ≠ 0) : y ∈ t4kkKd s₀ S₁ a ρ := by
  obtain ⟨h123, h4⟩ := mul_ne_zero_iff.1 h
  obtain ⟨h12, h3⟩ := mul_ne_zero_iff.1 h123
  obtain ⟨h1, -⟩ := mul_ne_zero_iff.1 h12
  refine ⟨⟨⟨?_, ?_⟩, mem_of_cutT_ne h1⟩, subset_tsupport _ h4⟩
  · by_contra hc
    exact h3 (Real.smoothTransition.zero_of_nonpos (by linarith [not_le.1 hc]))
  · by_contra hc
    exact h4 (hfar _ y (not_le.1 hc))

lemma t4kk_isCompact_Kd (ρ : S2 → ℝ) : IsCompact (t4kkKd s₀ S₁ a ρ) :=
  (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_tsupport ρ).preimage (t4kkP_continuous _ _))

lemma t4kk_Kd_sub_strip (ρ : S2 → ℝ) : t4kkKd s₀ S₁ a ρ ⊆ openStrip := by
  rintro y ⟨⟨-, h1, h2⟩, -⟩
  exact ⟨mem_univ _, by linarith, by linarith⟩

lemma t4kk_isOpen_Ud : IsOpen (t4kkUd z' s₀ a) :=
  (isOpen_Ioo.preimage continuous_snd).inter
    ((isOpen_extChartAt_source _).preimage (t4kkP_continuous _ _))

lemma t4kk_Kd_sub_Ud {ρ : S2 → ℝ} (hρ : tsupport ρ ⊆ discSet (X := sphere3) z' ε') :
    t4kkKd s₀ S₁ a ρ ⊆ t4kkUd z' s₀ a := by
  rintro y ⟨⟨-, h1, h2⟩, h3⟩
  exact ⟨⟨by linarith, by linarith⟩, (hρ h3).1⟩

lemma t4kk_contDiffAt_Fd {y : ℝ × ℝ}
    (hy : t4kkP s₀ (thetaN a) y ∈ (extChartAt 𝓘(ℝ, E2) z').source) :
    ContDiffAt ℝ ∞ (t4kkFd z' ε' s₀ a) y := by
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z')
      (t4kkP s₀ (thetaN a) y) :=
    contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E2)])
  have h2 := contMDiffAt_iff_contDiffAt.1 (h1.comp y (t4kkP_contMDiff s₀ (thetaN a) y))
  exact (contDiff_placeInv (X := sphere3) z' ε').contDiffAt.comp y h2

lemma t4kk_discPt_Fd (hε' : ε' ≠ 0) {y : ℝ × ℝ}
    (hy : t4kkP s₀ (thetaN a) y ∈ (extChartAt 𝓘(ℝ, E2) z').source) :
    sphere3.discPt z' ε' (t4kkFd z' ε' s₀ a y) = t4kkP s₀ (thetaN a) y :=
  discPt_placeInv (X := sphere3) hε' hy

lemma t4kk_Gd_Fd (hε' : ε' ≠ 0) {y : ℝ × ℝ} (hy : y ∈ t4kkUd z' s₀ a) :
    t4kkGd z' ε' s₀ a (t4kkFd z' ε' s₀ a y) = y := by
  obtain ⟨⟨h1, h2⟩, hs⟩ := hy
  rw [t4kkGd, t4kk_discPt_Fd hε' hs, t4kkH_t4kkP, cSgn_expPolar_theta,
    logE_expPolar (by linarith) (by linarith)]
  ext <;> simp

lemma t4kk_differentiableAt_Gd (hε' : ε' ≠ 0) {y : ℝ × ℝ} (hy : y ∈ t4kkUd z' s₀ a) :
    DifferentiableAt ℝ (t4kkGd z' ε' s₀ a) (t4kkFd z' ε' s₀ a y) := by
  obtain ⟨⟨h1, h2⟩, hs⟩ := hy
  have hsrc : sphere3.discPt z' ε' (t4kkFd z' ε' s₀ a y) ∈ t4kkH.source := by
    rw [t4kk_discPt_Fd hε' hs]; exact t4kkP_mem_source _ _ _
  have hw : ContDiffAt ℝ ∞ (fun p => t4kkH (sphere3.discPt z' ε' p)) (t4kkFd z' ε' s₀ a y) :=
    contMDiffAt_iff_contDiffAt.1 ((t4kkH_contMDiffAt hsrc).comp _
      ((contMDiff_discPt sphere3_chartsOnto z' ε') _))
  have hsl : cSgn a * t4kkH (sphere3.discPt z' ε' (t4kkFd z' ε' s₀ a y)) ∈
      Complex.slitPlane := by
    rw [t4kk_discPt_Fd hε' hs, t4kkH_t4kkP, cSgn_expPolar_theta]
    exact expPolar_mem_slitPlane (by linarith) (by linarith)
  have hm : ContDiffAt ℝ ∞ (fun p => cSgn a * t4kkH (sphere3.discPt z' ε' p))
      (t4kkFd z' ε' s₀ a y) := contDiffAt_const.mul hw
  exact ((ContDiffAt.comp (t4kkFd z' ε' s₀ a y) (g := logE)
    (f := fun p => cSgn a * t4kkH (sphere3.discPt z' ε' p)) (contDiffAt_logE hsl) hm).add
      contDiffAt_const).differentiableAt (by simp)

lemma t4kk_mapsTo_Fd {ρ : S2 → ℝ} (hρ : tsupport ρ ⊆ discSet (X := sphere3) z' ε') :
    MapsTo (t4kkFd z' ε' s₀ a) (t4kkKd s₀ S₁ a ρ) openStrip := fun _ hy =>
  discD_sub (hρ hy.2).2

/-- **The change of charts from the neck, piece `a`, to the disc `(z', ε')` of `S²`.** -/
theorem t4kk_exists_Dd (hε' : ε' ≠ 0) {ρ : S2 → ℝ}
    (hρ : tsupport ρ ⊆ discSet (X := sphere3) z' ε') :
    ∃ D : ChartChange, D.K = t4kkKd s₀ S₁ a ρ ∧ ∀ y ∈ D.K, D.ψ y = t4kkFd z' ε' s₀ a y := by
  obtain ⟨D, hK, hψ⟩ := exists_chartChange_of_leftInv (t4kk_isCompact_Kd ρ)
    (t4kk_Kd_sub_strip ρ) t4kk_isOpen_Ud (t4kk_Kd_sub_Ud hρ)
    (fun y hy => (t4kk_contDiffAt_Fd hy.2).contDiffWithinAt)
    (fun y hy => t4kk_Gd_Fd hε' hy)
    (fun y hy => t4kk_differentiableAt_Gd hε' (t4kk_Kd_sub_Ud hρ hy)) (t4kk_mapsTo_Fd hρ)
  exact ⟨D, hK, fun y hy => hψ y (hK ▸ hy)⟩

lemma t4kk_contDiff_Cd (ρ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯)
    (hρ : tsupport ρ ⊆ discSet (X := sphere3) z' ε') :
    ContDiff ℝ ∞ (t4kkCd z' ε' s₀ a ρ) := by
  set V : Set (ℝ × ℝ) := t4kkP s₀ (thetaN a) ⁻¹' discSet (X := sphere3) z' ε'
  have hVo : IsOpen V := (isOpen_discSet _ _).preimage (t4kkP_continuous _ _)
  set W : Set (ℝ × ℝ) := (t4kkP s₀ (thetaN a) ⁻¹' tsupport ρ)ᶜ
  have hWo : IsOpen W := ((isClosed_tsupport _).preimage (t4kkP_continuous _ _)).isOpen_compl
  have hN : ContDiff ℝ ∞ (t4kkNd s₀ a ρ) := by
    have hρc : ContDiff ℝ ∞ fun y => ρ (t4kkP s₀ (thetaN a) y) :=
      contMDiff_iff_contDiff.1 (ρ.contMDiff.comp (t4kkP_contMDiff _ _))
    exact (((contDiff_cutT.comp contDiff_snd).mul
      ((contDiff_tauT a).comp (contDiff_snd.add contDiff_const))).mul
      (Real.smoothTransition.contDiff.comp contDiff_fst)).mul hρc
  refine contDiff_of_open_cover hVo hWo (fun y => ?_) (fun y hy => ?_) (fun y hy => ?_)
  · by_cases h : y ∈ W
    · exact Or.inr h
    · exact Or.inl (hρ (not_not.1 h))
  · have hf := t4kk_contDiffAt_Fd (ε' := ε') hy.1
    have hpos : 0 < discCut (t4kkFd z' ε' s₀ a y) := discCut_pos hy.2
    exact (hN.contDiffAt.div (contDiff_discCut.contDiffAt.comp y hf) hpos.ne').contDiffWithinAt
  · simp [t4kkCd, t4kkNd, image_eq_zero_of_notMem_tsupport hy]

lemma t4kk_tsupport_Cd {ρ : S2 → ℝ} (hfar : ∀ β (y : ℝ × ℝ), S₁ < y.1 → ρ (t4kkP s₀ β y) = 0) :
    tsupport (t4kkCd z' ε' s₀ a ρ) ⊆ t4kkKd s₀ S₁ a ρ := by
  refine closure_minimal (fun y hy => t4kk_mem_Kd_of_ne hfar ?_) (t4kk_isCompact_Kd ρ).isClosed
  intro h
  exact hy (by simp [t4kkCd, h])

lemma t4kk_Cd_mul {ρ : S2 → ℝ} (hρ : tsupport ρ ⊆ discSet (X := sphere3) z' ε')
    (hfar : ∀ β (y : ℝ × ℝ), S₁ < y.1 → ρ (t4kkP s₀ β y) = 0) {D : ChartChange}
    (hDK : D.K = t4kkKd s₀ S₁ a ρ) (hDψ : ∀ y ∈ D.K, D.ψ y = t4kkFd z' ε' s₀ a y)
    (y : ℝ × ℝ) : t4kkCd z' ε' s₀ a ρ y * discCut (D.ψ y) = t4kkNd s₀ a ρ y := by
  by_cases h : t4kkNd s₀ a ρ y = 0
  · simp [t4kkCd, h]
  · have hK := t4kk_mem_Kd_of_ne hfar h
    have hpos : 0 < discCut (t4kkFd z' ε' s₀ a y) := discCut_pos (hρ hK.2).2
    rw [hDψ y (hDK ▸ hK), t4kkCd, div_mul_cancel₀ _ hpos.ne']

/-- **A neck piece**: for a smooth `ρ` supported in the disc of `(z', ε')` and vanishing for
`s > S₁` in the polar coordinates, a change of charts `D` and a smooth coefficient `c`
supported in `D.K` with `c · (f ∘ ψ) = cutT(t) τ_a(t + θ_a) β(s) ρ(σ) · F(σ)`,
`σ = σ₋₁⁻¹(e^{-2π(s + s₀ + i(t + θ_a))})`, for every disc representative
`f = β_disc · (F ∘ discPt_{z',ε'})`. -/
theorem t4kk_neckPiece (hε' : ε' ≠ 0) (s₀ : ℝ) (a : Fin 2)
    {ρ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯} (hρ : tsupport ρ ⊆ discSet (X := sphere3) z' ε')
    {S₁ : ℝ} (hfar : ∀ β (y : ℝ × ℝ), S₁ < y.1 → ρ (t4kkP s₀ β y) = 0) :
    ∃ D : ChartChange, ∃ c : ℝ × ℝ → ℝ, ∃ (_ : ContDiff ℝ ∞ c) (_ : tsupport c ⊆ D.K),
      ∀ (F : S2 → ℝ) (f : ℝ × ℝ → ℝ),
        f =ᵐ[cyl] (fun q => discCut q * F (sphere3.discPt z' ε' q)) →
        (fun y => c y * f (D.ψ y)) =ᵐ[cyl]
          fun y => t4kkNd s₀ a ρ y * F (t4kkP s₀ (thetaN a) y) := by
  obtain ⟨D, hDK, hDψ⟩ := t4kk_exists_Dd (S₁ := S₁) (s₀ := s₀) (a := a) hε' hρ
  have hs : tsupport (t4kkCd z' ε' s₀ a ρ) ⊆ D.K := hDK ▸ t4kk_tsupport_Cd hfar
  refine ⟨D, t4kkCd z' ε' s₀ a ρ, t4kk_contDiff_Cd ρ hρ, hs, fun F f hf => ?_⟩
  refine (D.comp_congr hs hf).trans (Eventually.of_forall fun y => ?_)
  by_cases hK : y ∈ D.K
  · have hK' : y ∈ t4kkKd s₀ S₁ a ρ := hDK ▸ hK
    have hsrc : t4kkP s₀ (thetaN a) y ∈ (extChartAt 𝓘(ℝ, E2) z').source := (hρ hK'.2).1
    change t4kkCd z' ε' s₀ a ρ y * (discCut (D.ψ y) * F (sphere3.discPt z' ε' (D.ψ y))) = _
    rw [← mul_assoc, t4kk_Cd_mul hρ hfar hDK hDψ, hDψ y hK, t4kk_discPt_Fd hε' hsrc]
  · have h0 : t4kkNd s₀ a ρ y = 0 := by
      by_contra h; exact hK (hDK ▸ t4kk_mem_Kd_of_ne hfar h)
    change t4kkCd z' ε' s₀ a ρ y * _ = t4kkNd s₀ a ρ y * F (t4kkP s₀ (thetaN a) y)
    rw [ChartChange.eq_zero_off hs hK, h0, zero_mul, zero_mul]

end NeckTarget

end GWMemoir
