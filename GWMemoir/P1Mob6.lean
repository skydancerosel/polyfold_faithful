import GWMemoir.P1Cls7Reg
import GWMemoir.P1BunZ4

/-!
# The Cauchy–Riemann operator at a removable singularity

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.3 (p. 8: `∂̄_J u`) and
Theorem 1.12 (p. 9), for `Q = S² = ℙ¹`, `J = jStd`.  The objects of the nodal charts over a
nodal domain are of class `(3, δ₀)` at the nodal points, where they need not be differentiable,
and their `∂̄_J` need not be continuous there.  At a zero of the Cauchy–Riemann section the map
is holomorphic off the nodal points; Riemann's removable singularity theorem in the holomorphic
charts then gives `∂̄_J = 0` at the nodal points too, with no continuity of `∂̄_J`:

* **`p1mob6_dbar_rem`**: a map `h : S² → S²`, continuous at a point `y₀` where a holomorphic chart
  `σ_s` vanishes, differentiable with `∂̄_{jStd} h = 0` on a punctured neighbourhood of `y₀`, has
  `∂̄_{jStd} h (y₀) = 0` (read in the charts `σ_s` at `y₀` and `σ_{±1}` at `h(y₀)`, `h` is
  `σ_{s'}⁻¹ ∘ F ∘ σ_s` with `F` complex differentiable at `0`,
  `Complex.differentiableOn_compl_singleton_and_continuousAt_iff`);
* **`p1mob6_dbar_pt2`**: the same at `e₂`; `p1mob6_dbar_pt2_hyps`: every Möbius map meets its
  hypotheses;
* **`p1mob6_hz1_zero`**, **`p1mob6_hz1`**: on the ghost-bubble charts `N_{s,j}`, at a zero of
  `p1gb10g` the object is holomorphic, with no continuity of its `∂̄` (the field `hz1` of
  `P1GBNodal`; compare `GWMemoir.p1bz_hz1_zero`, `GWMemoir.p1bz_hz1`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- `∂̄_{jStd} h (y) = 0` gives `dh ∘ j = j ∘ dh` at `y`. -/
lemma p1mob6_holo_at {h : S2 → S2} {y : S2} (hcr : sphere3.dbar jStd h y = 0) (v : E2) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y (jStdMap y v) =
      jStdMap (h y) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y v) := by
  set T : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y with hT
  have h1 : sphere3.dbar jStd h y v = 0 := by rw [hcr]; rfl
  change (1 / 2 : ℝ) • (T v + jStdMap (h y) (T (jStdMap y v))) = 0 at h1
  have h2 : T v + jStdMap (h y) (T (jStdMap y v)) = 0 :=
    (smul_eq_zero.1 h1).resolve_left (by norm_num)
  have hJJ : ∀ (q : S2) (w : E2), jStdMap q (jStdMap q w) = -w := fun q w => by
    have := congrArg (fun L => L w) (jStdMap_sq q)
    simpa using this
  have h3 := congrArg (jStdMap (h y)) h2
  rw [map_add, hJJ, map_zero] at h3
  rw [add_neg_eq_zero] at h3
  exact h3.symm

/-- **`∂̄_{jStd}` at a removable singularity**: a map `h : S² → S²`, continuous at a point `y₀`
where a holomorphic chart `σ_s` vanishes, differentiable with `∂̄_{jStd} h = 0` at the points of
a punctured neighbourhood of `y₀`, has `∂̄_{jStd} h (y₀) = 0`. -/
theorem p1mob6_dbar_rem {s : ℝ} (hs : s ^ 2 = 1) {y₀ : S2} (hτs : y₀ ∈ (holChart s hs).source)
    (hτ0 : holChart s hs y₀ = 0) {h : S2 → S2} (hc : ContinuousAt h y₀)
    (hd : ∀ᶠ y in 𝓝 y₀, y ≠ y₀ →
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y ∧ sphere3.dbar jStd h y = 0) :
    sphere3.dbar jStd h y₀ = 0 := by
  set τ := holChart s hs with hτ
  have hτ0' : τ.symm 0 = y₀ := by rw [← hτ0]; exact τ.left_inv hτs
  obtain ⟨s', hs', hmem⟩ : ∃ s' : ℝ, ∃ hs' : s' ^ 2 = 1, h y₀ ∈ (holChart s' hs').source := by
    rcases p1cls_mem_source_or (h y₀) with h1 | h1
    exacts [⟨1, by norm_num, h1⟩, ⟨-1, by norm_num, h1⟩]
  set σ := holChart s' hs' with hσ
  set F : ℂ → ℂ := fun z => σ (h (τ.symm z)) with hF
  have hτsc : Continuous τ.symm := (contMDiff_holChart_symm s hs).continuous
  have hcomp : ContinuousAt (fun z => h (τ.symm z)) 0 := by
    have : ContinuousAt h (τ.symm 0) := by rw [hτ0']; exact hc
    exact this.comp hτsc.continuousAt
  have hmem0 : h (τ.symm 0) ∈ σ.source := by rw [hτ0']; exact hmem
  obtain ⟨W, hWsub, hWo, hy₀W⟩ := _root_.mem_nhds_iff.1 hd
  set V : Set ℂ := (fun z => h (τ.symm z)) ⁻¹' σ.source ∩ τ.symm ⁻¹' W with hVdef
  have hV : V ∈ 𝓝 (0 : ℂ) := Filter.inter_mem
    (hcomp.preimage_mem_nhds (σ.open_source.mem_nhds hmem0))
    (hτsc.continuousAt.preimage_mem_nhds (hWo.mem_nhds (by rw [hτ0']; exact hy₀W)))
  have hdiffV : DifferentiableOn ℂ F (V \ {0}) := fun z hz => by
    have hz0 : τ.symm z ≠ y₀ := fun e => hz.2 (by
      have h1 := congrArg τ e
      rw [τ.right_inv (mem_univ z), hτ0] at h1
      exact h1)
    obtain ⟨hdz, hcz⟩ := hWsub hz.1.2 hz0
    exact (p1h_differentiableAt_chart hs hs' hdz hz.1.1
      (p1mob6_holo_at hcz)).differentiableWithinAt
  have hFc : ContinuousAt F 0 :=
    ContinuousAt.comp (g := σ) (f := fun z => h (τ.symm z)) (σ.continuousAt hmem0) hcomp
  have hFd : DifferentiableAt ℂ F 0 :=
    ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hV).1
      ⟨hdiffV, hFc⟩).differentiableAt hV
  have hFm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (τ y₀) := by
    rw [hτ0]; exact mdifferentiableAt_iff_differentiableAt.2 (hFd.restrictScalars ℝ)
  have hτm : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) τ y₀ := (holChart_holo s hs y₀ hτs).1
  have hσm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) σ.symm (F (τ y₀)) :=
    mdifferentiable_holChart_symm s' hs' _
  have heq : h =ᶠ[𝓝 y₀] fun y => σ.symm (F (τ y)) := by
    have hev : ∀ᶠ y in 𝓝 y₀, y ∈ τ.source ∧ h y ∈ σ.source :=
      Filter.Eventually.and (τ.open_source.mem_nhds hτs)
        (hc.preimage_mem_nhds (σ.open_source.mem_nhds hmem))
    filter_upwards [hev] with y hy
    change h y = σ.symm (σ (h (τ.symm (τ y))))
    rw [τ.left_inv hy.1, σ.left_inv hy.2]
  have hFy : σ.symm (F (τ y₀)) = h y₀ := by
    change σ.symm (σ (h (τ.symm (τ y₀)))) = h y₀
    rw [τ.left_inv hτs, σ.left_inv hmem]
  set A : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y₀ with hA
  set B : ℂ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) σ.symm (F (τ y₀)) with hB
  set DF : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) F (τ y₀) with hDFdef
  set Dτ : E2 →L[ℝ] ℂ := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) τ y₀ with hDτ
  have hH : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => σ.symm (F (τ y))) y₀
      (B.comp (DF.comp Dτ)) :=
    hσm.hasMFDerivAt.comp y₀ (hFm.hasMFDerivAt.comp y₀ hτm.hasMFDerivAt)
  have hH' : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y₀ (B.comp (DF.comp Dτ)) :=
    hH.congr_of_eventuallyEq heq
  have hT : A = B.comp (DF.comp Dτ) := hH'.mfderiv
  -- `dF` is complex linear
  have hDF : ∀ w : ℂ, DF (Complex.I * w) = Complex.I * DF w := fun w => by
    have e : DF = (fderiv ℂ F 0).restrictScalars ℝ := by
      rw [hDFdef, mfderiv_eq_fderiv, hτ0, hFd.fderiv_restrictScalars ℝ]
    rw [e]
    change fderiv ℂ F 0 (Complex.I * w) = Complex.I * fderiv ℂ F 0 w
    rw [← smul_eq_mul, map_smul, smul_eq_mul]
  have hJ : ∀ v, A (jStdMap y₀ v) = jStdMap (h y₀) (A v) := fun v => by
    rw [hT]
    simp only [ContinuousLinearMap.comp_apply]
    have e3 : Dτ (jStdMap y₀ v) = Complex.I * Dτ v := (holChart_holo s hs y₀ hτs).2 v
    rw [e3, hDF]
    have e4 := DtauS_I s' hs' (F (τ y₀)) (DF (Dτ v))
    change DtauS s' hs' (F (τ y₀)) _ = jStdMap (h y₀) (DtauS s' hs' (F (τ y₀)) _)
    rw [e4]
    change jStdMap (σ.symm (F (τ y₀))) _ = _
    rw [hFy]
  have hJJ : ∀ (q : S2) (w : E2), jStdMap q (jStdMap q w) = -w := fun q w => by
    have := congrArg (fun L => L w) (jStdMap_sq q)
    simpa using this
  refine ContinuousLinearMap.ext fun v => ?_
  change (1 / 2 : ℝ) • (A v + jStdMap (h y₀) (A (jStdMap y₀ v))) = 0
  rw [hJ, hJJ, add_neg_cancel, smul_zero]

/-- **`∂̄_{jStd}` at a removable singularity at `e₂`**: a map `h : S² → S²`, continuous at `e₂`,
differentiable with `∂̄_{jStd} h = 0` at every point near `e₂` other than `e₂`, has
`∂̄_{jStd} h (e₂) = 0`. -/
theorem p1mob6_dbar_pt2 {h : S2 → S2} (hc : ContinuousAt h (pt 2))
    (hd : ∀ᶠ y in 𝓝 (pt 2), y ≠ pt 2 →
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h y ∧ sphere3.dbar jStd h y = 0) :
    sphere3.dbar jStd h (pt 2) = 0 :=
  p1mob6_dbar_rem (by norm_num) pt2_mem_holChart_neg_source holChart_neg_pt2 hc hd

/-- **The hypotheses of `p1mob6_dbar_pt2` are met** by every Möbius map `M_p`. -/
theorem p1mob6_dbar_pt2_hyps (p : p1Conf3) :
    ContinuousAt (p1Mob p) (pt 2) ∧ ∀ᶠ y in 𝓝 (pt 2), y ≠ pt 2 →
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1Mob p) y ∧ sphere3.dbar jStd (p1Mob p) y = 0 := by
  obtain ⟨hc, hd, hcr⟩ := p1c7_mdiff_pt2_hyps p
  exact ⟨hc, Eventually.of_forall fun y hy => ⟨hd y hy, by rw [hcr]; rfl⟩⟩

/-! ## 2. The zeros on the ghost-bubble charts -/

section N

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} (F : P1GBNFit D) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))

/-- **The second direction over `a = 0` with no continuity of `∂̄`**: on the points of `N_{s,j}`
with `a = 0` and `‖η‖ < p1bzRadF F`, at a zero of `p1gb10g` the object is holomorphic.  Off the
nodal points as in `GWMemoir.p1bz_hz1_zero`; at the nodal points by `p1mob6_dbar_pt2`. -/
theorem p1mob6_hz1_zero (s : Fin 3) (j : Fin nN) (x : (p1gbΨ D In h322 (.N s j)).O)
    (ha0 : x.down.1.1 = 0) (hr : ‖x.down.1.2‖ < p1bzRadF F) (h : p1gb10g F In h322 s j x = 0) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj x)).dbar jStd = 0 := by
  rw [p1bz_obj_zero In h322 s j x ha0]
  change (p1NDom0 s).dbar jStd (p1NMap0 p1NLoc (D.cN s j)
    (p1NEta D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN x.down.1.2)) = 0
  rw [p1bz_kEta F]
  set y := p1gb10ι F 0 x.down.1.2 with hy
  have hyr : ‖y‖ < p1bzRadF F := by rw [hy, p1bz_norm]; exact hr
  obtain ⟨H, hsm, -⟩ := p1bzRad_spec F.C F.hL F.hs0 hyr
  have hN : ntN F.C ntNodeDiscs_centre2 y = 0 := by
    have h0 : p1gb10G F x.down.1 = 0 := (p1gb13_g_eq_zero_iff F In h322 s j x).1 h
    rw [p1gb10G_apply, p1bz_L_zero F _ ha0, ntFillG_zero] at h0
    exact h0
  have hrep := H.rep
  rw [hN] at hrep
  have hf : ∀ σ : ℝ, _ := fun σ => g5_eq_zero_of_far F.C H.unit H.c1 hrep (ntFi_isFar_zero σ)
  have he : ntExp ntCentre2 F.C.L (ntKEta F.C y) = p1NPre p1NLoc (ntKEta F.C y) :=
    (ntbg_exp_two F.C (ntKEta F.C y)).trans (by rw [F.hL])
  set u := p1NMap0 p1NLoc (D.cN s j) (ntKEta F.C y) with hu
  have hz : ∀ y' : sphTree2.X.S,
      sphTree2.X.dbar jStd (ntExp ntCentre2 F.C.L (ntKEta F.C y)) y' = 0 →
      (p1NDom0 s).dbar jStd u y' = 0 := fun y' h' => by
    rw [he] at h'
    exact (p1nc_dbar_aut_eq_zero_iff (p1NDom0 s) (p1MobAut (D.cN s j)) _ y').2 h'
  obtain ⟨hcS, -, hrepS, -⟩ := ntKEta_spec F.C y
  have hcont : Continuous u := by
    have h1 : Continuous fun y' => id (ntExp ntCentre2 F.C.L (ntKEta F.C y) y') :=
      ntoc_continuous F.C F.C.L (M := id) contMDiff_id hcS hsm
    have h2 : Continuous (p1NPre p1NLoc (ntKEta F.C y)) := by
      rw [← he]; exact h1
    exact (p1MobAut (D.cN s j)).smooth_φ.continuous.comp h2
  -- off the nodal points
  have hnode : ∀ o, F.C.A.node o ∈ twoSpheres.nodalPts := fun o => by
    rw [← p1nb_nodalPts]
    exact F.C.A.node_nodal o
  have hoff : ∀ y' : twoSpheres.S, y' ∉ twoSpheres.nodalPts → (p1NDom0 s).dbar jStd u y' = 0 := by
    intro y' hy'
    rcases F.C.A.cover y' with ⟨i, p, hp, rfl⟩ | ⟨o, rfl | ⟨p, hp, rfl⟩⟩
    · exact hz _ ((hf 0).1 i p hp)
    · exact absurd (hnode o) hy'
    · exact hz _ ((hf (p.1 + 1)).2 o p hp (by linarith))
  have hdiff : ∀ y' : twoSpheres.S, y' ∉ twoSpheres.nodalPts →
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) u y' := by
    intro y' hy'
    have hy'' : y' ∉ sphTree2.X.nodalPts := by rw [p1nb_nodalPts]; exact hy'
    have h1 := ntoc_contMDiffAt F.C F.C.L (p1MobAut (D.cN s j)).smooth_φ hcS hrepS hsm hy''
    have h2 : (fun y'' => (p1MobAut (D.cN s j)).φ (ntExp ntCentre2 F.C.L (ntKEta F.C y) y'')) =
        u := by
      funext y''; rw [he]; rfl
    rw [h2] at h1
    exact h1.mdifferentiableAt (by norm_num)
  have hinl : MDifferentiable 𝓘(ℝ, E2) 𝓘(ℝ, E2) (@Sum.inl S2 S2) :=
    (ContMDiff.inl (n := ∞)).mdifferentiable (by simp)
  have hinr : MDifferentiable 𝓘(ℝ, E2) 𝓘(ℝ, E2) (@Sum.inr S2 S2) :=
    (ContMDiff.inr (n := ∞)).mdifferentiable (by simp)
  funext y'
  by_cases hy' : y' ∈ twoSpheres.nodalPts
  · rcases twoSpheres_nodal_cases hy' with e | e <;> subst e
    · refine (p1nc_dbar_inl u (pt 2)).trans ?_
      refine p1mob6_dbar_pt2 (hcont.comp continuous_inl).continuousAt
        (Eventually.of_forall fun z hz => ⟨?_, ?_⟩)
      · exact (hdiff _ (p1c7_inl_not_nodal hz)).comp z (hinl z)
      · exact (p1nc_dbar_inl u z).symm.trans (hoff _ (p1c7_inl_not_nodal hz))
    · refine (p1nc_dbar_inr u (pt 2)).trans ?_
      refine p1mob6_dbar_pt2 (hcont.comp continuous_inr).continuousAt
        (Eventually.of_forall fun z hz => ⟨?_, ?_⟩)
      · exact (hdiff _ (p1c7_inr_not_nodal hz)).comp z (hinr z)
      · exact (p1nc_dbar_inr u z).symm.trans (hoff _ (p1c7_inr_not_nodal hz))
  · exact hoff y' hy'

variable {F} in
/-- **The field `hz1` of `P1GBNodal` on the ghost-bubble charts, with no continuity of `∂̄`**:
for radii `rN s j ≤ p1bzRadF F`, at a zero of `p1gb10g` the object is holomorphic. -/
theorem p1mob6_hz1 (hrN : ∀ s j, D.rN s j ≤ p1bzRadF F) (s : Fin 3) (j : Fin nN)
    (x : (p1gbΨ D In h322 (.N s j)).O) (h : p1gb10g F In h322 s j x = 0) :
    ((p1gbLabel D).obj ((p1gbΨ D In h322 (.N s j)).obj x)).dbar jStd = 0 := by
  have hr : ‖x.down.1.2‖ < p1bzRadF F := (p1bz_norm_lt In h322 s j x).trans_le (hrN s j)
  by_cases ha0 : x.down.1.1 = 0
  · exact p1mob6_hz1_zero F In h322 s j x ha0 hr h
  · exact (p1bz_zero_iff_ne F In h322 s j x ha0
      (p1bz_eta_smooth_of_zero F In h322 s j x h) hr).2 h

end N

end GWMemoir
