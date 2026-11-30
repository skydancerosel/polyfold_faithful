import GWMemoir.LocAddBlkChart

/-!
# The multiplier `Γ` read in a chart of `S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), on `Q = S²`
at a holomorphic automorphism `φ` with `ex' = φ^*ex`.  In the chart of `S²` at `z`, with
`q = ψ_z⁻¹ x`, `v = Γ_{z → q} c`, `τ = τ_q v`, `e = ex(q, τ)` and `z' = φ z`, the multiplier
`Γ(q, v) = (Γ'(ex'(q, v), q))⁻¹ Γ(ex(q, τ), q)` of `GWMemoir.LocAddCmpPt` reads

  `Γ_{q → z} Γ(q, v) Γ_{z → q} = M_ψ ∘ (s2Gam_{z'}(ψ_{z'}(φ q), M_φ(q) c))⁻¹ ∘ M_φ(e) ∘
    s2Gam_z(x, Γ_{q → z} τ)`

with `M_φ`, `M_ψ` the tangent maps of `φ`, `φ⁻¹` read in the charts (`GWMemoir.tcMat`) and
`s2Gam` the radial transport read in the charts (`GWMemoir.s2Gam`).

* `lbGam z x c t`: the right side, with `t` in place of `Γ_{q → z} τ`;
* **`lbGam_eq`**: the identity, where `ex'(q, v)` lies in the hemisphere of `q`, `e` in the
  chart at `z` and `φ q`, `φ e` in the chart at `z'`;
* **`contDiffAt_lbGam`**: `(x, c) ↦ lbGam z x c (t(x, c))` is `C^∞` at every point where `t` is
  `C^∞` and these conditions hold, with both transports invertible.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

namespace HolAutS2

variable (Φ : HolAutS2) (z : S2)

/-- **The chart reading of the multiplier `Γ`**, with `t` the chart reading of `τ`. -/
def lbGam (x c t : E2) : E2 →L[ℝ] E2 :=
  (tcMat Φ.ψ (Φ.φ z) (Φ.φ (lbq z x))).comp ((Ring.inverse (s2Gam jStd (Φ.φ z)
    (extChartAt 𝓘(ℝ, E2) (Φ.φ z) (Φ.φ (lbq z x)), tcMat Φ.φ z (lbq z x) c))).comp
      ((tcMat Φ.φ z (s2Ex z (x, t))).comp (s2Gam jStd z (x, t))))

/-- `Γ_{z' → φ q} M_φ(q) c = dφ_q v`. -/
lemma tcc_tcMat {x : E2} (c : E2)
    (hq : Φ.φ (lbq z x) ∈ (extChartAt 𝓘(ℝ, E2) (Φ.φ z)).source) :
    tangentCoordChange 𝓘(ℝ, E2) (Φ.φ z) (Φ.φ (lbq z x)) (Φ.φ (lbq z x))
      (tcMat Φ.φ z (lbq z x) c) = Φ.d (lbq z x) (lbv z (x, c)) :=
  s2_tcc_inv _ _ hq _

/-- The inverse of the transport at `z'`, conjugated. -/
lemma inverse_s2Gam_conj {x : E2} (c : E2)
    (hq : Φ.φ (lbq z x) ∈ (extChartAt 𝓘(ℝ, E2) (Φ.φ z)).source)
    (hE : ncM_ex ⟨Φ.φ (lbq z x), Φ.d (lbq z x) (lbv z (x, c))⟩ ∈
      (extChartAt 𝓘(ℝ, E2) (Φ.φ z)).source) :
    Ring.inverse (s2Gam jStd (Φ.φ z)
      (extChartAt 𝓘(ℝ, E2) (Φ.φ z) (Φ.φ (lbq z x)), tcMat Φ.φ z (lbq z x) c)) =
    (tangentCoordChange 𝓘(ℝ, E2) (Φ.φ (lbq z x)) (Φ.φ z) (Φ.φ (lbq z x))).comp
      ((Ring.inverse (ncM_localAddition.transport jStd (Φ.φ (lbq z x))
        (Φ.d (lbq z x) (lbv z (x, c))))).comp
        (tangentCoordChange 𝓘(ℝ, E2) (Φ.φ z)
          (ncM_ex ⟨Φ.φ (lbq z x), Φ.d (lbq z x) (lbv z (x, c))⟩)
          (ncM_ex ⟨Φ.φ (lbq z x), Φ.d (lbq z x) (lbv z (x, c))⟩))) := by
  set z' := Φ.φ z
  set Q := Φ.φ (lbq z x)
  set E := ncM_ex ⟨Q, Φ.d (lbq z x) (lbv z (x, c))⟩
  have hQ : (extChartAt 𝓘(ℝ, E2) z').symm (extChartAt 𝓘(ℝ, E2) z' Q) = Q :=
    (extChartAt 𝓘(ℝ, E2) z').left_inv hq
  have hc := Φ.tcc_tcMat z c hq
  have hEx : s2Ex z' (extChartAt 𝓘(ℝ, E2) z' Q, tcMat Φ.φ z (lbq z x) c) = E := by
    rw [s2Ex_eq]
    simp only [hQ]
    rw [hc]
    exact congrArg (fun p : S2 => ncM_ex ⟨p, Φ.d (lbq z x) (lbv z (x, c))⟩) hQ
  have hdom : (extChartAt 𝓘(ℝ, E2) z' Q, tcMat Φ.φ z (lbq z x) c) ∈ s2Dom z' := by
    simp only [s2Dom, mem_preimage]
    rw [hEx]; exact hE
  have hT : ∀ (p : S2) (w : E2), p = Q → ncM_localAddition.transport jStd p w =
      ncM_localAddition.transport jStd Q w := by
    rintro p w rfl; rfl
  have hG := s2Gam_eq jStd z' hdom
  have e1 : s2Gam jStd z' (extChartAt 𝓘(ℝ, E2) z' Q, tcMat Φ.φ z (lbq z x) c) =
      (s2TccUnit z' E hE : E2 →L[ℝ] E2) *
        ncM_localAddition.transport jStd Q (Φ.d (lbq z x) (lbv z (x, c))) *
        ((s2TccUnit z' Q hq)⁻¹ : (E2 →L[ℝ] E2)ˣ) := by
    rw [hG]
    simp only [hQ]
    rw [hc, hEx, hT _ _ hQ]
    rfl
  rw [e1, s2_inverse_conj, inv_inv]
  rfl

variable {Φ z}

/-- **The chart reading of the multiplier**: with `q = ψ_z⁻¹ x`, `v = Γ_{z → q} c` and
`t = Γ_{q → z} τ_q v`, where `ex'(q, v)` lies in the hemisphere of `q`, `e = ex(q, τ_q v)` in the
chart at `z`, and `φ q`, `φ e` in the chart at `φ z`. -/
theorem lbGam_eq (x c : E2)
    (hv : (Φ.pull ncM_localAddition).ex ⟨lbq z x, lbv z (x, c)⟩ ∈ ncM_hemi (lbq z x))
    (he : ncM_ex ⟨lbq z x, lacTau (Φ.pull ncM_localAddition) (lbq z x) (lbv z (x, c))⟩ ∈
      (extChartAt 𝓘(ℝ, E2) z).source)
    (hq : Φ.φ (lbq z x) ∈ (extChartAt 𝓘(ℝ, E2) (Φ.φ z)).source)
    (he' : Φ.φ (ncM_ex ⟨lbq z x, lacTau (Φ.pull ncM_localAddition) (lbq z x)
      (lbv z (x, c))⟩) ∈ (extChartAt 𝓘(ℝ, E2) (Φ.φ z)).source) :
    Φ.lbGam z x c (tangentCoordChange 𝓘(ℝ, E2) (lbq z x) z (lbq z x)
        (lacTau (Φ.pull ncM_localAddition) (lbq z x) (lbv z (x, c)))) =
      (tangentCoordChange 𝓘(ℝ, E2) (lbq z x) z (lbq z x)).comp
        ((lacGam (Φ.pull ncM_localAddition) jStd (lbq z x) (lbv z (x, c))).comp
          (tangentCoordChange 𝓘(ℝ, E2) z (lbq z x) (lbq z x))) := by
  set L := Φ.pull ncM_localAddition
  set q := lbq z x
  set v := lbv z (x, c)
  set τ := lacTau L q v
  set e := ncM_ex ⟨q, τ⟩
  have hq0 : q ∈ (extChartAt 𝓘(ℝ, E2) z).source := s2_symm_mem_source z x
  have hτ : tangentCoordChange 𝓘(ℝ, E2) z q q (tangentCoordChange 𝓘(ℝ, E2) q z q τ) = τ :=
    s2_tcc_inv z q hq0 τ
  have hEx : s2Ex z (x, tangentCoordChange 𝓘(ℝ, E2) q z q τ) = e := by
    rw [s2Ex_eq]
    change ncM_ex ⟨q, tangentCoordChange 𝓘(ℝ, E2) z q q (tangentCoordChange 𝓘(ℝ, E2) q z q τ)⟩
      = e
    rw [hτ]
  have hdom : (x, tangentCoordChange 𝓘(ℝ, E2) q z q τ) ∈ s2Dom z := by
    simp only [s2Dom, mem_preimage]
    rw [hEx]; exact he
  -- `e' = ex(φ q, dφ_q v) = φ e`
  have hE : ncM_ex ⟨Φ.φ q, Φ.d q v⟩ = Φ.φ e := by
    have h1 : e = L.ex ⟨q, v⟩ := ex_lacTau hv
    rw [h1]
    exact (Φ.right _).symm
  have hE' : ncM_ex ⟨Φ.φ q, Φ.d q v⟩ ∈ (extChartAt 𝓘(ℝ, E2) (Φ.φ z)).source := by
    rw [hE]; exact he'
  have hR := Φ.inverse_s2Gam_conj z c hq hE'
  have hG := s2Gam_eq jStd z hdom
  have hpull := lacGam_pull Φ hv
  refine ContinuousLinearMap.ext fun w => ?_
  rw [lbGam, hR, hG, hpull]
  simp only [ContinuousLinearMap.comp_apply]
  rw [hEx]
  change tcMat Φ.ψ (Φ.φ z) (Φ.φ q) _ = _
  rw [← Φ.bunMat_dinv z q]
  simp only [bunMat, ContinuousLinearMap.comp_apply]
  have h3 : ∀ a, tcMat Φ.φ z e a = tangentCoordChange 𝓘(ℝ, E2) (Φ.φ e) (Φ.φ z) (Φ.φ e)
      (Φ.d e (tangentCoordChange 𝓘(ℝ, E2) z e e a)) := fun a => rfl
  have hτ' : tangentCoordChange 𝓘(ℝ, E2) z ((extChartAt 𝓘(ℝ, E2) z).symm x)
      ((extChartAt 𝓘(ℝ, E2) z).symm x) (tangentCoordChange 𝓘(ℝ, E2) q z q τ) = τ := hτ
  rw [h3, s2_tcc_inv z e he, ← hE, s2_tcc_inv _ _ hE', s2_tcc_inv _ _ hq, hτ']
  rfl

/-! ## Smoothness -/

lemma contDiffAt_of_contMDiffAt {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : S2 → Y} {h : E2 × E2 → S2} {xc : E2 × E2}
    (hF : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, Y) ∞ F (h xc))
    (hh : ContMDiffAt 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2) ∞ h xc) :
    ContDiffAt ℝ ∞ (fun xc => F (h xc)) xc :=
  contMDiffAt_iff_contDiffAt.1 (hF.comp xc hh)

lemma contMDiff_lbq_fst : ContMDiff 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2) ∞ fun xc : E2 × E2 => lbq z xc.1 :=
  (contMDiff_s2_symm z).comp contDiff_fst.contMDiff

lemma contDiffAt_inverse {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Y → E2 →L[ℝ] E2} {y : Y} (hf : ContDiffAt ℝ ∞ f y) (hu : IsUnit (f y)) :
    ContDiffAt ℝ ∞ (fun y => Ring.inverse (f y)) y := by
  have h2 : ContDiffAt ℝ ∞ Ring.inverse (f y) := by
    have := contDiffAt_ringInverse ℝ (n := ∞) hu.unit
    rwa [hu.unit_spec] at this
  exact h2.comp y hf

variable (Φ z) in
/-- The conditions under which `lbGam` is smooth. -/
def LbGood (xc : E2 × E2) (t : E2) : Prop :=
  (xc.1, t) ∈ s2Dom z ∧ Φ.φ (lbq z xc.1) ∈ (chartAt E2 (Φ.φ z)).source ∧
    Φ.φ (s2Ex z (xc.1, t)) ∈ (chartAt E2 (Φ.φ z)).source ∧
    (extChartAt 𝓘(ℝ, E2) (Φ.φ z) (Φ.φ (lbq z xc.1)), tcMat Φ.φ z (lbq z xc.1) xc.2) ∈
      s2Dom (Φ.φ z) ∧
    IsUnit (s2Gam jStd (Φ.φ z)
      (extChartAt 𝓘(ℝ, E2) (Φ.φ z) (Φ.φ (lbq z xc.1)), tcMat Φ.φ z (lbq z xc.1) xc.2))

/-- **`lbGam` is smooth** at every point where `t` is smooth and `LbGood` holds. -/
theorem contDiffAt_lbGam {t : E2 × E2 → E2} {xc : E2 × E2} (ht : ContDiffAt ℝ ∞ t xc)
    (hg : Φ.LbGood z xc (t xc)) :
    ContDiffAt ℝ ∞ (fun xc => Φ.lbGam z xc.1 xc.2 (t xc)) xc := by
  obtain ⟨hd, hq, he, hd', hu⟩ := hg
  have hq0 : lbq z xc.1 ∈ (chartAt E2 z).source := by
    rw [← extChartAt_source 𝓘(ℝ, E2)]; exact s2_symm_mem_source z xc.1
  have hφq : ContMDiffAt 𝓘(ℝ, E2 × E2) 𝓘(ℝ, E2) ∞ (fun xc : E2 × E2 => Φ.φ (lbq z xc.1)) xc :=
    (Φ.smooth_φ _).comp xc (contMDiff_lbq_fst xc)
  -- `M_ψ`
  have hψ : Φ.ψ (Φ.φ (lbq z xc.1)) ∈ (chartAt E2 (Φ.ψ (Φ.φ z))).source := by
    rw [Φ.left, Φ.left]; exact hq0
  have P1 : ContDiffAt ℝ ∞ (fun xc : E2 × E2 => tcMat Φ.ψ (Φ.φ z) (Φ.φ (lbq z xc.1))) xc :=
    contDiffAt_of_contMDiffAt (contMDiffAt_tcMat Φ.smooth_ψ hq hψ) hφq
  -- `M_φ(q)` and the point of the second transport
  have hq1 : Φ.φ (lbq z xc.1) ∈ (chartAt E2 (Φ.φ z)).source := hq
  have P2a : ContDiffAt ℝ ∞ (fun xc : E2 × E2 => tcMat Φ.φ z (lbq z xc.1)) xc :=
    contDiffAt_of_contMDiffAt (contMDiffAt_tcMat Φ.smooth_φ hq0 hq1) (contMDiff_lbq_fst xc)
  have P2b : ContDiffAt ℝ ∞
      (fun xc : E2 × E2 => extChartAt 𝓘(ℝ, E2) (Φ.φ z) (Φ.φ (lbq z xc.1))) xc := by
    have h := (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E2)) (n := ∞) hq1).comp xc hφq
    exact contMDiffAt_iff_contDiffAt.1 h
  have P2c : ContDiffAt ℝ ∞ (fun xc : E2 × E2 =>
      (extChartAt 𝓘(ℝ, E2) (Φ.φ z) (Φ.φ (lbq z xc.1)), tcMat Φ.φ z (lbq z xc.1) xc.2)) xc :=
    P2b.prodMk (P2a.clm_apply contDiffAt_snd)
  have P2 : ContDiffAt ℝ ∞ (fun xc : E2 × E2 => Ring.inverse (s2Gam jStd (Φ.φ z)
      (extChartAt 𝓘(ℝ, E2) (Φ.φ z) (Φ.φ (lbq z xc.1)), tcMat Φ.φ z (lbq z xc.1) xc.2))) xc := by
    have h : ContDiffAt ℝ ∞ (fun xc : E2 × E2 => s2Gam jStd (Φ.φ z)
        (extChartAt 𝓘(ℝ, E2) (Φ.φ z) (Φ.φ (lbq z xc.1)), tcMat Φ.φ z (lbq z xc.1) xc.2)) xc := by
      have hG : ContDiffAt ℝ ∞ (s2Gam jStd (Φ.φ z))
          (extChartAt 𝓘(ℝ, E2) (Φ.φ z) (Φ.φ (lbq z xc.1)), tcMat Φ.φ z (lbq z xc.1) xc.2) :=
        (contDiffOn_s2Gam jStd (Φ.φ z)).contDiffAt ((isOpen_s2Dom _).mem_nhds hd')
      have h2 := hG.comp xc P2c
      unfold Function.comp at h2
      exact h2
    exact contDiffAt_inverse h hu
  -- `M_φ(e)`
  have hxt : ContDiffAt ℝ ∞ (fun xc : E2 × E2 => (xc.1, t xc)) xc := contDiffAt_fst.prodMk ht
  have he0 : s2Ex z (xc.1, t xc) ∈ (chartAt E2 z).source := by
    rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hd
  have P3 : ContDiffAt ℝ ∞ (fun xc : E2 × E2 => tcMat Φ.φ z (s2Ex z (xc.1, t xc))) xc :=
    contDiffAt_of_contMDiffAt (contMDiffAt_tcMat Φ.smooth_φ he0 he)
      ((contMDiff_s2Ex z _).comp xc hxt.contMDiffAt)
  -- the first transport
  have P4 : ContDiffAt ℝ ∞ (fun xc : E2 × E2 => s2Gam jStd z (xc.1, t xc)) xc := by
    have hG : ContDiffAt ℝ ∞ (s2Gam jStd z) (xc.1, t xc) :=
      (contDiffOn_s2Gam jStd z).contDiffAt ((isOpen_s2Dom z).mem_nhds hd)
    have h2 := hG.comp xc hxt
    unfold Function.comp at h2
    exact h2
  exact P1.clm_comp (P2.clm_comp (P3.clm_comp P4))

end HolAutS2

end GWMemoir
