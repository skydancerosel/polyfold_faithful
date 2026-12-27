import SFT.Orbit.StraightenDepth

/-!
# The straightenings for large depths

The straightenings `ρ_L : EndX → EndX` (`rhoX`) converge to the identity for `L → ∞`, locally uniformly, in the topology of `EndX`, that is,
in the norm with the full weight on `ℝ⁺ × S¹`.  With the real gluing parameter `a_L`, `φ(|a_L|) = 2L`, in place of `L`, the family is sc-smooth
up to `a = 0`, where it is the identity.  The terms are those of Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Propositions
3.46 and 3.48.

* `jointPar`: the parameters `(c + ε₁, m + Δ, β(s - R/2 - 2) h + 𝒟)` as a function of `(a, p)`; **`isScSmooth_jointPar`**: it is
  sc-smooth for `|a| < 1/4`, with `a = 0` included; `jointPar_zero`.
* `rhoX_eq_jointPar`: for `a = a_L` these are parameters of `ρ_L(v)`, if the loop at the depth `L` is close to the asymptotic one.
* **`eventually_mem_domX`**: for every `v₀` the elements `v` near `v₀` are in the domain of `ρ_L` for all large `L`.
* **`tendsto_rhoX`**: `ρ_L(v) → v₀` for `L → ∞`, `v → v₀`; **`exists_rhoX_mapsTo`**: every neighbourhood of `v₀` contains `ρ_L(M)` for a
  neighbourhood `M` of `v₀` and all large `L`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology
open scoped ContDiff Manifold
open Polyfold Polyfold.MPolyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair

variable {N : ℕ} {D : DiskPair} {o : WOrbitRN N} {β : ℝ → ℝ} (hβ : IsCutoff β) {γ₀ : S1 → RN N} (hγ₀ : γ₀ ∈ o.cls)
  (A : AveragingCoordinate (orbitLoop hγ₀)) (x₀ : D.X.Dec) (y₀ : D.Y.Dec)

/-! ## 1. The slice, relative to the asymptotic orbit cylinder -/

section Slice

variable {L : ℝ} (hL : 26 ≤ L)

include hL in
/-- `μ(L, ·) = γ₀(k · + m) + e`. -/
lemma loopAt_eq_add (p : (zdSc o) 0) : loopAt x₀ L (resX (zdLift hγ₀ x₀ y₀ p)) =
    coveredLoop (orbitLoop hγ₀) o.k (p.1.2.2.1 : S1) + avgCurve o.δ o.δ_pos.le o.δ_mono (depthPar L) (dblX o 0 p.2) := by
  ext1 t
  rw [ContinuousMap.add_apply, avgCurve_apply (depthPar_ne (by linarith)) (norm_depthPar_lt hL), midVal_dblX hL]
  refine (congrArg Prod.snd (resX_zdLift hγ₀ x₀ y₀ p (posL L, t))).trans ?_
  change γ₀ (o.k • t + _) + _ = γ₀ ((o.k : ℤ) • t + _) + _
  rw [natCast_zsmul]

include hL in
/-- `∮ b(L, t) dt = T L + c + ε₁`. -/
lemma meanAt_eq_add (p : (zdSc o) 0) : meanAt x₀ L (resX (zdLift hγ₀ x₀ y₀ p)) =
    o.T * L + p.1.1 + avgShift o.δ o.δ_pos.le o.δ_mono (depthPar L) (dblX o 0 p.2) := by
  rw [avgShift_eq (depthPar_ne (by linarith)) (norm_depthPar_lt hL), meanAt]
  have e : ∀ t : ℝ, ((resX (zdLift hγ₀ x₀ y₀ p)).1 (sigmaP x₀ (posL L, (t : S1)))).1 =
      (o.T * L + p.1.1) + (midVal (depthPar_ne (by linarith)) (norm_depthPar_lt hL) (dblX o 0 p.2) (t : S1)).1 := fun t => by
    rw [midVal_dblX hL, resX_zdLift]
    simp only [orbQ, Prod.fst_add, coe_posL (show (0 : ℝ) ≤ L by linarith)]
  have hc : Continuous fun t : ℝ => (midVal (depthPar_ne (by linarith)) (norm_depthPar_lt hL) (dblX o 0 p.2) (t : S1)).1 :=
    continuous_fst.comp ((continuous_midVal _ _ _).comp continuous_coeCircle)
  simp only [e]
  rw [intervalIntegral.integral_add intervalIntegrable_const (hc.intervalIntegrable _ _)]
  simp

end Slice

/-! ## 2. The family, with the depth as a gluing parameter -/

section Joint

variable {A} {ε : ℝ} (hε : A.GoodRadius ε)

/-- The space `ℂ ⊕ (ℝ⁴ ⊕ H^{3,δ})` of the pairs `(a, p)`. -/
abbrev depthSc (o : WOrbitRN N) : ScBanach := (ScBanach.const ℂ).prod (zdSc o)

/-- **The parameters of the straightened map**, for the gluing parameter `a`. -/
def jointPar (x : (depthSc o) 0) : (zdSc o) 0 :=
  (avgPar hε o.k x.1 x.2.1 (dblX o 0 x.2.2),
    keepCut o hβ x.1 0 x.2.2 + diffTerm hβ (contDiff_orbitLoop hγ₀) hε o.k x.1 x.2.1 (dblX o 0 x.2.2))

variable (o) in
/-- The set `|a| < 1/4`. -/
def depthDom : Set ((depthSc o) 0) := {x | ‖(x.1 : ℂ)‖ < 1 / 4}

lemma isOpen_depthDom : IsOpen (depthDom o) := isOpen_lt (continuous_norm.comp continuous_fst) continuous_const

/-- **The family is sc-smooth**, `a = 0` included. -/
theorem isScSmooth_jointPar : IsScSmooth (E := depthSc o) (F := zdSc o) (depthDom o) (jointPar hβ hγ₀ hε) := by
  have hU : IsScDomain (depthSc o) (depthDom o) := Orbit.isScDomain_of_isOpen isOpen_depthDom
  have h1 : IsScSmooth (E := depthSc o) (F := ScBanach.const ℂ) (depthDom o) fun x => x.1 := (fstSc _ _).isScSmooth hU
  have h2 : IsScSmooth (E := depthSc o) (F := ScBanach.const Par4) (depthDom o) fun x => x.2.1 :=
    ((fstSc _ _).comp (sndSc _ _)).isScSmooth hU
  have h3 : IsScSmooth (E := depthSc o) (F := WeightedOrbit.sc o) (depthDom o) fun x => x.2.2 :=
    ((sndSc _ _).comp (sndSc _ _)).isScSmooth hU
  have h4 : IsScSmooth (E := depthSc o) (F := WeightedOrbit.sc o) (depthDom o) fun x => dblX o 0 x.2.2 :=
    ((dblX o).comp ((sndSc _ _).comp (sndSc _ _))).isScSmooth hU
  have hB : ∀ x ∈ depthDom o, ‖x.1‖ < 1 / 4 := fun _ hx => hx
  have g1 := isScSmooth_avgPar hβ (contDiff_orbitLoop hγ₀) hε o.k hU h1 hB h2 h4
  have g2 := isScSmooth_diffTerm hβ (contDiff_orbitLoop hγ₀) hε o.k hU h1 hB h2 h4 o.δ_pos
  have g3 : IsScSmooth (E := depthSc o) (F := WeightedOrbit.sc o) (depthDom o) fun x => keepCut o hβ x.1 0 x.2.2 :=
    isScSmooth_family_comp hU Metric.isOpen_ball (fun n => isScFam_keepCut hβ n) h1 h3 fun x hx => by
      simpa using (hB x hx).trans (by norm_num)
  exact g1.scPair hU (g3.add hU g2)

lemma jointPar_zero (p : (zdSc o) 0) : jointPar hβ hγ₀ hε ((0 : ℂ), p) = (p.1, keepX o 0 p.2) := by
  refine Prod.ext (avgPar_zero hε o.k p.1 _) ?_
  change keepCut o hβ 0 0 p.2 + diffTerm hβ (contDiff_orbitLoop hγ₀) hε o.k 0 p.1 (dblX o 0 p.2) = _
  rw [diffTerm_zero, add_zero, keepCut_zero]

lemma resX_jointPar_zero (p : (zdSc o) 0) :
    resX (zdLift hγ₀ x₀ y₀ (jointPar hβ hγ₀ hε ((0 : ℂ), p))) = resX (zdLift hγ₀ x₀ y₀ p) :=
  endX_ext x₀ fun q => by rw [jointPar_zero, resX_zdLift, resX_zdLift]; rfl

/-- **The family is the straightening**, if the loop at the depth `L` is close to the asymptotic loop. -/
theorem rhoX_eq_jointPar {L : ℝ} (hL : 26 ≤ L) (p : (zdSc o) 0)
    (he : ‖avgCurve o.δ o.δ_pos.le o.δ_mono (depthPar L) (dblX o 0 p.2)‖ ≤ ε / 2) :
    rhoX hβ hγ₀ A x₀ L (resX (zdLift hγ₀ x₀ y₀ p)) = resX (zdLift hγ₀ x₀ y₀ (jointPar hβ hγ₀ hε (depthPar L, p))) := by
  have hL0 : 0 < L := by linarith
  have hc : meanAt x₀ L (resX (zdLift hγ₀ x₀ y₀ p)) - o.T * L =
      p.1.1 + avgShift o.δ o.δ_pos.le o.δ_mono (depthPar L) (dblX o 0 p.2) := by
    rw [meanAt_eq_add hγ₀ x₀ y₀ hL]; ring
  have hm : loopAverage A.toFun o.k (loopAt x₀ L (resX (zdLift hγ₀ x₀ y₀ p))) =
      ((p.1.2.2.1 + avgPhase hε o.k (depthPar L) p.1.2.2.1 (dblX o 0 p.2) : ℝ) : S1) := by
    rw [loopAt_eq_add hγ₀ x₀ y₀ hL, loopAverage_eq_add_phaseShift hε o.k _ fun t => (ContinuousMap.norm_coe_le_norm _ t).trans he,
      AddCircle.coe_add]
    rfl
  have hs : ∀ (p' : Par4) (q : HalfP), stdP o.T (orbitLoop hγ₀) o.k p' q = orbQ o γ₀ p'.1 (p'.2.2.1 : S1) q.1.1 q.2 := fun p' q => by
    rw [stdP, orbQ, natCast_zsmul]; rfl
  refine endX_ext x₀ fun q => ?_
  rw [rhoX_apply hβ hγ₀ A x₀ hL0, hc, hm, resX_zdLift, resX_zdLift]
  simp only [jointPar]
  rw [valP_add, valP_keepCut hβ (depthPar_ne hL0), valP_diffTerm hβ (contDiff_orbitLoop hγ₀) hε o.k o.T, hs, hs, glLength_depthPar hL0,
    mul_div_cancel_left₀ L (two_ne_zero' ℝ), ← smul_add]
  simp only [avgPar]
  congr 2
  abel

end Joint

/-! ## 3. The limit `L → ∞` -/

section Limit

/-- The curve `e` is small for large depths. -/
lemma tendsto_avgCurve_depth (w₀ : (WeightedOrbit.sc o) 0) : Tendsto (fun q : ℝ × (WeightedOrbit.sc o) 0 =>
    avgCurve o.δ o.δ_pos.le o.δ_mono (depthPar q.1) (dblX o 0 q.2)) (atTop ×ˢ 𝓝 w₀) (𝓝 0) := by
  have h1 : ContinuousOn (fun x : ℂ × (WeightedOrbit.sc o) 0 => avgCurve o.δ o.δ_pos.le o.δ_mono x.1 (dblX o 0 x.2))
      {x | ‖x.1‖ < 1 / 4} := continuousOn_avgCurve_comp continuousOn_fst
    (((dblX o 0).continuous.comp continuous_snd).continuousOn) fun _ hx => hx
  have hO : IsOpen {x : ℂ × (WeightedOrbit.sc o) 0 | ‖x.1‖ < 1 / 4} :=
    isOpen_lt (continuous_norm.comp continuous_fst) continuous_const
  have h2 := h1.continuousAt (hO.mem_nhds (show ((0 : ℂ), w₀) ∈ _ by simp))
  have h3 : Tendsto (fun q : ℝ × (WeightedOrbit.sc o) 0 => (depthPar q.1, q.2)) (atTop ×ˢ 𝓝 w₀) (𝓝 ((0 : ℂ), w₀)) := by
    rw [nhds_prod_eq]
    exact (tendsto_depthPar.comp tendsto_fst).prodMk tendsto_snd
  have h4 := h2.tendsto.comp h3
  rwa [show avgCurve o.δ o.δ_pos.le o.δ_mono ((0 : ℂ), w₀).1 (dblX o 0 ((0 : ℂ), w₀).2) = 0 from avgCurve_zero _] at h4

/-- Parameters which depend continuously on the element. -/
lemma exists_param_near (v₀ : EndX D o) : ∃ (κ : EndX D o → (zdSc o) 0), ContinuousAt κ v₀ ∧
    ∀ᶠ v in 𝓝 v₀, resX (zdLift hγ₀ x₀ y₀ (κ v)) = v := by
  obtain ⟨U, κ, hu, hκ, h⟩ := exists_zdLift_section hγ₀ x₀ y₀ (fillX hγ₀ x₀ y₀ v₀)
  have hc := continuous_fillX (D := D) hγ₀ x₀ y₀
  refine ⟨κ ∘ fillX hγ₀ x₀ y₀, ContinuousAt.comp (hκ.continuousOn.continuousAt (hκ.isOpen.mem_nhds hu)) hc.continuousAt, ?_⟩
  filter_upwards [(hκ.isOpen.preimage hc).mem_nhds hu] with v hv
  rw [comp_apply, h _ hv, resX_fillX]

/-- **Every element near `v₀` is in the domain of `ρ_L`** for all large `L`. -/
theorem eventually_mem_domX (v₀ : EndX D o) : ∀ᶠ q : ℝ × EndX D o in atTop ×ˢ 𝓝 v₀, q.2 ∈ domX hγ₀ A x₀ q.1 := by
  obtain ⟨κ, hκ, h⟩ := exists_param_near hγ₀ x₀ (Classical.arbitrary D.Y.Dec) v₀
  obtain ⟨ε, hε, hA⟩ := A.exists_coveredLoop_add_mem
  have h1 : Tendsto (fun q : ℝ × EndX D o => (q.1, (κ q.2).2)) (atTop ×ˢ 𝓝 v₀) (atTop ×ˢ 𝓝 (κ v₀).2) :=
    tendsto_fst.prodMk ((continuous_snd.continuousAt.comp hκ).tendsto.comp tendsto_snd)
  have h2 := ((tendsto_avgCurve_depth (κ v₀).2).comp h1).norm
  rw [norm_zero] at h2
  filter_upwards [h2.eventually_lt_const hε, tendsto_fst.eventually (eventually_ge_atTop 26), tendsto_snd.eventually h] with q h3 h4 h5
  have h6 := loopAt_eq_add hγ₀ x₀ (Classical.arbitrary D.Y.Dec) h4 (κ q.2)
  rw [h5] at h6
  change loopAt x₀ q.1 q.2 ∈ degreeLoops A.toFun A.domain o.k
  rw [h6]
  exact (hA _ _ _ fun t => (ContinuousMap.norm_coe_le_norm _ t).trans_lt h3).2

/-- **The straightenings converge to the identity**, in the topology of `EndX`, locally uniformly. -/
theorem tendsto_rhoX (v₀ : EndX D o) :
    Tendsto (fun q : ℝ × EndX D o => rhoX hβ hγ₀ A x₀ q.1 q.2) (atTop ×ˢ 𝓝 v₀) (𝓝 v₀) := by
  let y₀ : D.Y.Dec := Classical.arbitrary _
  obtain ⟨κ, hκ, h⟩ := exists_param_near hγ₀ x₀ y₀ v₀
  obtain ⟨ε, hε⟩ := A.exists_goodRadius
  have h1 : Tendsto (fun q : ℝ × EndX D o => (q.1, (κ q.2).2)) (atTop ×ˢ 𝓝 v₀) (atTop ×ˢ 𝓝 (κ v₀).2) :=
    tendsto_fst.prodMk ((continuous_snd.continuousAt.comp hκ).tendsto.comp tendsto_snd)
  have h2 := ((tendsto_avgCurve_depth (κ v₀).2).comp h1).norm
  rw [norm_zero] at h2
  have g1 : ContinuousAt (jointPar hβ hγ₀ hε) ((0 : ℂ), κ v₀) :=
    ((isScSmooth_jointPar hβ hγ₀ hε) 0).continuousOn_base.continuousAt (isOpen_depthDom.mem_nhds (by simp [depthDom]))
  have g2 : Continuous fun p => resX (zdLift (D := D) hγ₀ x₀ y₀ p) :=
    continuous_resX.comp (continuousOn_univ.1 (isScSmoothMap_zdLift hγ₀ x₀ y₀).continuousOn)
  have g3 : Tendsto (fun q : ℝ × EndX D o => (depthPar q.1, κ q.2)) (atTop ×ˢ 𝓝 v₀) (𝓝 ((0 : ℂ), κ v₀)) := by
    rw [nhds_prod_eq]
    exact (tendsto_depthPar.comp tendsto_fst).prodMk (hκ.tendsto.comp tendsto_snd)
  have g4 := (g2.continuousAt.comp g1).tendsto.comp g3
  have e : resX (zdLift hγ₀ x₀ y₀ (jointPar hβ hγ₀ hε ((0 : ℂ), κ v₀))) = v₀ := by
    rw [resX_jointPar_zero]; exact h.self_of_nhds
  rw [comp_apply, e] at g4
  refine g4.congr' ?_
  filter_upwards [h2.eventually_le_const (half_pos hε.1), tendsto_fst.eventually (eventually_ge_atTop 26), tendsto_snd.eventually h]
    with q h3 h4 h5
  have h6 := rhoX_eq_jointPar hβ hγ₀ x₀ y₀ hε h4 (κ q.2) h3
  rw [h5] at h6
  exact h6.symm

/-- **The values of the straightenings of large depth are close to the element**: for every neighbourhood `O` of `v₀` there are a depth
`L₀` and a neighbourhood `M` of `v₀` such that `ρ_L(M) ⊆ O` for all `L ≥ L₀`. -/
theorem exists_rhoX_mapsTo (v₀ : EndX D o) {O : Set (EndX D o)} (hO : O ∈ 𝓝 v₀) : ∃ L₀ : ℝ, ∃ M ∈ 𝓝 v₀, ∀ L ≥ L₀,
    M ⊆ domX hγ₀ A x₀ L ∧ MapsTo (rhoX hβ hγ₀ A x₀ L) M O := by
  have h := (eventually_mem_domX hγ₀ A x₀ v₀).and ((tendsto_rhoX hβ hγ₀ A x₀ v₀).eventually hO)
  obtain ⟨p, hp, M, hM, h'⟩ := Filter.eventually_prod_iff.1 h
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 hp
  exact ⟨L₀, {v | M v}, hM, fun L hL => ⟨fun v hv => (h' (hL₀ L hL) hv).1, fun v hv => (h' (hL₀ L hL) hv).2⟩⟩

end Limit

end SFT
