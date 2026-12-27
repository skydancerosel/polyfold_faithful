import SFT.Perturbation.ProductPositionCylVarTangent
import SFT.Perturbation.ProductPositionCyl
import SFT.Perturbation.ProductPositionExt
import SFT.Filler.SectionCenter
import SFT.Building.BuildingNecks

/-!
# A field in the space of maps for every form along a trivial cylinder

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 9, §18.3.

* `exists_punctData_chart`: the data of the asymptotic constants at a puncture, in the coordinate of the discs of the building. `deriv_loop_eq`: the limit loop is the loop of the standard map for the parameters of the centre.
* `fldP_polar`: the field of the parameters `m` is near an end the field with the constants `endConst m`.
* **`exists_fld_of_form`**: for every form `ε` of class `(2, δ₀)` along the building and every trivial cylinder `U` there is an element `w` of the space of maps such that the linearized operator of the field of `w` is `ε` on `U`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open TopologicalSpace (Opens)
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndSystem.EndBundle SFT.Filler

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J} {hB : B.IsBuilding 3 (δ.δ 0).δ}

/-! ## 1. The ends -/

/-- **The data at a puncture in the coordinate of the discs.** -/
theorem exists_punctData_chart (𝔅 : BuildingDisks B) (hl : ∀ m, B.IsBuilding (2 + m + 1) (δ.δ m).δ) {x : (NodedSurface.sigma Y).S} (hx : x ∈ B.punct) : ∃ D : PunctData (endSystem δ hB) J B.a B.u x, D.φ = 𝔅.chart x := by
  obtain ⟨P, hP⟩ := (hl 0).exists_orbit hx
  obtain ⟨ε, hε, hE⟩ : ∃ ε, IsEndSign ε ∧ ∀ m, (NodedSurface.sigma Y).HasEnd (2 + m + 1) ((δ.δ m).δ (some P)) ε P.1 B.a B.u x := by
    rcases hx with hp | hp
    · exact ⟨1, Or.inl rfl, fun m => (hl m).end_pos x hp P hP⟩
    · exact ⟨-1, Or.inr rfl, fun m => (hl m).end_neg x hp P hP⟩
  obtain ⟨c, γ, h1⟩ := BuildingData.IsBuilding.orbitEndAt_chart hl hB.finite_punct hP hε hE (chart_hol (𝔅 := 𝔅) x)
  obtain ⟨D, h2, -⟩ := exists_punctData (W := endSystem δ hB) (Or.inl hx) h1.end_
  exact ⟨D, h2⟩

variable {𝔅 : BuildingDisks B} {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0}

/-- The limit loop is the loop of the standard map. -/
theorem loop_eq (h₀ : IsCenter 𝔅 L v₀) (𝒜 : Ambient J (emC L)) {x : (NodedSurface.sigma Y).S} (e : PEnd B) (hx : x = e.pt) (D : PunctData (endSystem δ hB) J B.a B.u x) (hD : D.φ = 𝔅.chart x) (t : ℝ) :
    emC L (D.q t) = crdN N (L.emb (L.γ e.pt ((e.sgn * covOf B e.pt * t + e.phase (ZSp.par v₀) : ℝ) : AddCircle (1 : ℝ)))) := by
  subst hx
  have hs : Tendsto (fun s : ℝ => (s, t)) atTop (comap Prod.fst atTop) := tendsto_comap_iff.2 tendsto_id
  have h1 : Tendsto (fun s : ℝ => emC L (B.u ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) (s, t)))) atTop (𝓝 (emC L (D.q t))) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have h2 := D.end_.u_cls (fun q => emC L q i) ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).contDiff.contMDiff.comp 𝒜.emb.contMDiff) 2 0
    rw [hD] at h2
    have h3 := (tendsto_of_end le_rfl ((endSystem δ hB).pos e.pt) h2).comp hs
    have h4 := h3.add_const (emC L (D.q t) i)
    rw [zero_add] at h4
    exact h4.congr fun s => sub_add_cancel _ _
  have h2 : Tendsto (fun s : ℝ => emC L (B.u ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) (s, t)))) atTop (𝓝 (crdN N (L.emb (L.γ e.pt ((e.sgn * covOf B e.pt * t + e.phase (ZSp.par v₀) : ℝ) : AddCircle (1 : ℝ)))))) := by
    have h3 := (isMapWith_self (𝔅 := 𝔅) (L := L) (hB := hB) v₀).ends e
    have h4 := (tendsto_of_end (Nat.le_succ 2) ((δ.δ 0).pos _) h3).comp hs
    have h5 := (((crdN N).continuous.comp continuous_snd).tendsto _).comp h4
    have h6 := h5.add_const (crdN N (L.emb (L.γ e.pt ((e.sgn * covOf B e.pt * t + e.phase (ZSp.par v₀) : ℝ) : AddCircle (1 : ℝ)))))
    have h7 : crdN N (0 : ℝ × RN N).2 = 0 := map_zero _
    rw [comp_apply, h7, zero_add] at h6
    refine h6.congr' ?_
    obtain ⟨s, hs'⟩ := (chart_hol (𝔅 := 𝔅) e.pt).exists_polar_mem (hB.eventually_punct e.pt)
    filter_upwards [eventually_ge_atTop s] with s' h8
    have h9 := (hs' (s', t) h8).2.1
    rw [emC_center h₀ h9]
    change crdN N (_ - _ : ℝ × RN N).2 + _ = _
    rw [Prod.snd_sub, map_sub]
    exact sub_add_cancel _ _
  exact tendsto_nhds_unique h1 h2

theorem deriv_loop_eq (h₀ : IsCenter 𝔅 L v₀) (𝒜 : Ambient J (emC L)) {x : (NodedSurface.sigma Y).S} (e : PEnd B) (hx : x = e.pt) (D : PunctData (endSystem δ hB) J B.a B.u x) (hD : D.φ = 𝔅.chart x) (t : ℝ) :
    deriv (fun t => emC L (D.q t)) t = crdN N (deriv (fun t : ℝ => L.emb (L.γ e.pt ((e.sgn * covOf B e.pt * t + e.phase (ZSp.par v₀) : ℝ) : AddCircle (1 : ℝ)))) t) := by
  rw [show (fun t => emC L (D.q t)) = fun t => crdN N (L.emb (L.γ e.pt ((e.sgn * covOf B e.pt * t + e.phase (ZSp.par v₀) : ℝ) : AddCircle (1 : ℝ)))) from funext (loop_eq h₀ 𝒜 e hx D hD)]
  exact congrArg (fun T : ℝ →L[ℝ] Fin N → ℝ => T 1) ((crdN N).comp_fderiv (f := fun t : ℝ => L.emb (L.γ e.pt ((e.sgn * covOf B e.pt * t + e.phase (ZSp.par v₀) : ℝ) : AddCircle (1 : ℝ)))) (x := t))

/-- **The field of the parameters** near an end. -/
theorem fldP_polar (h₀ : IsCenter 𝔅 L v₀) (𝒜 : Ambient J (emC L)) {x : (NodedSurface.sigma Y).S} (e : PEnd B) (hx : x = e.pt) (D : PunctData (endSystem δ hB) J B.a B.u x) (hD : D.φ = 𝔅.chart x) (m : NPar B) {p : ℝ × ℝ} (hp : 1 ≤ p.1)
    (hy : (NodedSurface.sigma Y).polar (𝔅.chart x) p ∉ B.punct) :
    fldP 𝔅 L v₀ m ((NodedSurface.sigma Y).polar (𝔅.chart x) p) = ((endConst m e).1, (endConst m e).2 • deriv (fun t => emC L (D.q t)) p.2) := by
  let _ := hB.fintypeFree
  rw [deriv_loop_eq h₀ 𝒜 e hx D hD]
  subst hx
  have h1 := hasDerivAt_stdMap 𝔅 L hB (ZSp.par v₀) m e (p := p) (by linarith)
  have h2 : HasDerivAt (fun τ : ℝ => ZSp.par v₀ + τ • m) m 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const m).const_add (ZSp.par v₀)
  have h3 : HasFDerivAt (fun m : NPar B => stdMap 𝔅 L m ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) p)) (fderiv ℝ (fun m : NPar B => stdMap 𝔅 L m ((NodedSurface.sigma Y).polar (𝔅.chart e.pt) p)) (ZSp.par v₀)) (ZSp.par v₀) :=
    ((ParField.contDiff_stdMap (𝔅 := 𝔅) (L := L) hy hB).differentiable (by simp) _).hasFDerivAt
  have h4 := (h3.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by rw [zero_smul, add_zero])).unique h1
  rw [fldP, h4, Real.smoothTransition.one_of_one_le hp, one_smul]
  refine (cvT N).injective (((cvT N).apply_symm_apply _).trans ?_)
  rw [cvT_apply, ← map_smul, (crdN N).symm_apply_apply]

/-! ## 2. The field -/

variable {x₀ : (NodedSurface.sigma Y).S}

/-- **Every form along the building is on a trivial cylinder the value of the linearized operator** at a field given by an element of the space of maps. -/
theorem exists_fld_of_form [CompactSpace Q] (h₀ : IsCenter 𝔅 L v₀) (𝒜 : Ambient J (emC L)) (hl : ∀ m, (bld hB).IsLevel δ m) (h0 : ∀ z, B.IsTrivialCyl z → (bld hB).crSection δ z = 0) (ht : B.IsTrivialCyl x₀) (ε : (bld hB).mu δ 0) :
    ∃ w : (ZSp δ hB N) 0, ∀ y ∈ connectedComponent x₀, y ∉ (endSystem δ hB).pts → 𝒜.aP (emC L (B.u y)) (fldA 𝔅 L v₀ w y) = fldA 𝔅 L v₀ w y ∧ ∀ v, 𝒜.aP (emC L (B.u y)) ((1 / 2 : ℝ) • ((NodedSurface.sigma Y).d (fldA 𝔅 L v₀ w) y v +
      (fderiv ℝ 𝒜.aK (emC L (B.u y)) (fldA 𝔅 L v₀ w y).2 ((NodedSurface.sigma Y).d (ambMap (emC L) B.a B.u) y ((NodedSurface.sigma Y).j.J y v)) +
        𝒜.aK (emC L (B.u y)) ((NodedSurface.sigma Y).d (fldA 𝔅 L v₀ w) y ((NodedSurface.sigma Y).j.J y v))))) = hatV E (emC L) (B.u y) (ε.1 y v) := by
  classical
  have hsm : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u := Building.isSmoothCylMap hl
  let U : Opens (NodedSurface.sigma Y).S := ⟨connectedComponent x₀, isOpen_connectedComponent⟩
  have hU : IsClosed (U : Set (NodedSurface.sigma Y).S) := isClosed_connectedComponent
  have hsat : (endSystem δ hB).IsSaturated U := Building.isSaturated_cyl (α := bld hB) ht (U := U) rfl
  let W' := ((bld hB).ends δ).restr U hU
  have hΓ : ∀ y, y ∈ W'.pts ↔ y ∈ W'.Γ := fun y => ⟨fun h1 => h1.elim id fun h1 => by
    obtain ⟨p, hp, hyp⟩ := h1
    exact ((isCut_cyl ht).2 _ (pval_mem y) ⟨_, hp.1, Sym2.mem_map.2 ⟨y, hyp, rfl⟩⟩), Or.inl⟩
  have hfin : Fintype W'.Γ := W'.finite.fintype
  have hD : ∀ x : W'.Γ, ∃ D : PunctData (endSystem δ hB) J B.a B.u (pval hU x.1), D.φ = 𝔅.chart (pval hU x.1) := fun x => exists_punctData_chart 𝔅 hl x.2
  choose D hD using hD
  let D' : PunctChoice W' J (fun y => B.a (pval hU y)) (fun y => B.u (pval hU y)) := fun x => (D x).restr hsat
  obtain ⟨h, q, hq⟩ := Building.exists_cyl_solution (α := bld hB) 𝒜 hl h0 ht hU rfl D' ε
  let X₁ : ((NodedSurface.sigma Y).part U hU).S → ℝ × (Fin N → ℝ) := (D'.fields 𝒜 h).X q.1
  -- the parameters
  obtain ⟨m, hm⟩ := (endConstEquiv (B := B) (fun z => by rw [covOf, covOf, hB.orbit_iface _ _ z.2])).surjective fun e : PEnd B => if he : e.pt ∈ U then q.1 ⟨⟨e.pt, he⟩, e.pt_mem⟩ else 0
  have hm' : ∀ (e : PEnd B) (x : W'.Γ), pval hU x.1 = e.pt → endConst m e = q.1 x := fun e x hx => by
    have h1 : endConst m e = _ := congrFun hm e
    have he : e.pt ∈ U := hx ▸ pval_mem x.1
    rw [h1, dif_pos he]
    exact congrArg q.1 (Subtype.ext (pval_injective hx.symm))
  -- the difference of the fields at the ends
  let g : ((NodedSurface.sigma Y).part U hU).S → ℝ × (Fin N → ℝ) := fun y => if y ∈ W'.Γ then 0 else X₁ y - fldP 𝔅 L v₀ m (pval hU y)
  have hg0 : ∀ y ∈ W'.Γ, g y = 0 := fun y hy => if_pos hy
  have hg1 : ∀ y ∉ W'.Γ, g y = X₁ y - fldP 𝔅 L v₀ m (pval hU y) := fun y hy => if_neg hy
  have hne : ∀ y ∉ W'.Γ, ∀ᶠ z in 𝓝 y, z ∉ W'.Γ := fun y hy => W'.finite.isClosed.isOpen_compl.mem_nhds hy
  have hgs : ∀ y ∉ W'.Γ, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin N → ℝ)) ∞ g y := fun y hy => by
    have h1 := (D'.fields 𝒜 h).smooth q.1 y fun h2 => hy ((hΓ y).1 h2)
    have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin N → ℝ)) ∞ (fun y => fldP 𝔅 L v₀ m (pval hU y)) y := (smooth_fldP 𝔅 L v₀ m hy).comp y (contMDiff_pval y)
    exact (h1.sub h2).congr_of_eventuallyEq ((hne y hy).mono fun z hz => hg1 z hz)
  have hge : ∀ x : W'.Γ, EndClass 3 (W'.w 0 x.1) (fun p => g (((NodedSurface.sigma Y).part U hU).polar (down hU (𝔅.chart (pval hU x.1)) x.1) p)) (g x.1) := fun x => by
    obtain ⟨e, he⟩ := PEnd.exists_pt x.2
    have h1 := ((D' x).asy_field 𝒜 h (q.1 x)).cls 3 0
    have h2 := D'.fields_near 𝒜 h q.1 x
    have hc := chart_hol (𝔅 := 𝔅) (pval hU x.1)
    obtain ⟨s, hs⟩ := exists_polar_down hc
    obtain ⟨s', hs'⟩ := (isHolChart_down hc).exists_polar_nhds h2
    obtain ⟨s'', hs''⟩ := hc.exists_polar_mem (hB.eventually_punct (pval hU x.1))
    have hφ : (D' x).φ = down hU (𝔅.chart (pval hU x.1)) x.1 := by rw [← hD x]; rfl
    rw [hφ] at h1
    refine P1WiEnd.congr h1 (s₁ := max (max s s') (max s'' 1)) fun p hp => ?_
    have p1 : s ≤ p.1 := ((le_max_left _ _).trans (le_max_left _ _)).trans hp
    have p2 : s' ≤ p.1 := ((le_max_right _ _).trans (le_max_left _ _)).trans hp
    have p3 : s'' ≤ p.1 := ((le_max_left _ _).trans (le_max_right _ _)).trans hp
    have p4 : 1 ≤ p.1 := ((le_max_right _ _).trans (le_max_right _ _)).trans hp
    have h3 := (hs p p1).2
    have h4 := (hs'' p p3).2.1
    change _ = g _ - g x.1
    rw [hg0 x.1 x.2, sub_zero, hg1 _ (by change pval hU _ ∉ B.punct; rw [h3]; exact h4), h3, fldP_polar h₀ 𝒜 e he.symm (D x) (hD x) m p4 h4, hm' e x he.symm]
    exact congrArg (· - _) (hs' p p2).2.symm
  have hgc : ∀ y, ContinuousAt g y := fun y => by
    by_cases hy : y ∈ W'.Γ
    · exact continuousAt_of_endClass le_rfl (isHolChart_down (chart_hol (𝔅 := 𝔅) (pval hU y))) (hge ⟨y, hy⟩)
    · exact (hgs y hy).continuousAt
  have hgm : g ∈ W'.maps (ℝ × (Fin N → ℝ)) 3 (Nat.le_succ 2) 0 := by
    refine EndSystem.mem_maps.2 ⟨continuous_iff_continuousAt.2 hgc, hg0, fun x y hxy => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · have h1 : x ∈ W'.Γ := (hΓ x).1 (W'.mem_pts_left hxy)
      have h2 : y ∈ W'.Γ := (hΓ y).1 (W'.mem_pts_right hxy)
      rw [hg0 x h1, hg0 y h2]
    · exact ⟨_, isHolChart_down (chart_hol (𝔅 := 𝔅) (pval hU x)), hge ⟨x, (hΓ x).1 hx⟩⟩
    · exact SFT.hloc_of_contMDiff _ ((hne x fun h1 => hx (Or.inl h1)).mono fun z hz => hgs z hz)
  -- the element of the space of maps
  have hsec := EndSystem.EndBundle.sev_mem (isMatched_mapBundle 𝒜 h) q.2
  let S₁ : ((NodedSurface.sigma Y).part U hU).S → ℝ × (Fin N → ℝ) := fun y => sev (isMatched_mapBundle 𝒜 h) (Nat.le_succ 2) 0 y q.2
  have hS₁ : S₁ ∈ W'.maps (ℝ × (Fin N → ℝ)) 3 (Nat.le_succ 2) 0 := hsec.1
  have hcompat : EmbCompat (pval hU) W' (endSystem δ hB) := ⟨isEmb_pval U hU, fun _ h => h, fun _ _ h => h, fun y hy => (pts_restr hsat).2 hy, fun _ _ _ => rfl⟩
  have hS2 : (fun y => cvT N (S₁ y + g y)) ∈ W'.maps (ℝ × RN N) 3 (Nat.le_succ 2) 0 := maps_clm (Submodule.add_mem _ hS₁ hgm) (cvT N).toContinuousLinearMap
  have hS3 := hcompat.ext0_mem (fun _ h => h) (fun x y hxy hx => by
    obtain ⟨x', rfl⟩ := hx
    exact absurd ((isCut_cyl ht).2 _ (pval_mem x') ⟨_, hxy.1, Sym2.mem_mk_left _ _⟩) (hxy.2 _ (Sym2.mem_mk_left _ _))) (fun _ _ h => h) hS2
  obtain ⟨r, hr⟩ := EndSystem.exists_ev hS3
  refine ⟨ZSp.mk m r, fun y hyU hy => ?_⟩
  obtain ⟨y, rfl⟩ := exists_pval (hU := hU) (show y ∈ U from hyU)
  have hy' : y ∉ W'.pts := fun h1 => hy ((pts_restr hsat).1 h1)
  have hyΓ : y ∉ W'.Γ := fun h1 => hy' (Or.inl h1)
  have hf : ∀ z ∉ W'.Γ, fldA 𝔅 L v₀ (ZSp.mk m r) (pval hU z) = S₁ z + X₁ z := fun z hz => by
    rw [fldA_eq, ZSp.par_mk, ZSp.rest_mk, hr, EmbCompat.ext0_apply pval_injective, (cvT N).symm_apply_apply, hg1 z hz, add_assoc, sub_add_cancel]
  have hfe : (fun z => fldA 𝔅 L v₀ (ZSp.mk m r) (pval hU z)) =ᶠ[𝓝 y] fun z => S₁ z + X₁ z := (hne y hyΓ).mono fun z hz => hf z hz
  have hd : (NodedSurface.sigma Y).d (fldA 𝔅 L v₀ (ZSp.mk m r)) (pval hU y) = ((NodedSurface.sigma Y).part U hU).d (fun z => S₁ z + X₁ z) y :=
    (d_part (mdiff_fldA 𝔅 L v₀ _ hy)).symm.trans hfe.mfderiv_eq
  have hP : 𝒜.aP (emC L (B.u (pval hU y))) (S₁ y + X₁ y) = S₁ y + X₁ y := by
    rw [map_add]
    exact congrArg₂ (· + ·) (sev_proj (isMatched_mapBundle 𝒜 h) q.2 y) ((D'.fields 𝒜 h).proj q.1 y hy')
  refine ⟨by rw [hf y hyΓ]; exact hP, fun v => ?_⟩
  have hdu : (NodedSurface.sigma Y).d (ambMap (emC L) B.a B.u) (pval hU y) = ((NodedSurface.sigma Y).part U hU).d (ambMap (emC L) (fun y => B.a (pval hU y)) (fun y => B.u (pval hU y))) y :=
    (d_part (h := ambMap (emC L) B.a B.u) (((hsm.smooth _ hy).1.prodMk_space (smooth_emb 𝒜 (hsm.smooth _ hy).2)).mdifferentiableAt (by simp))).symm
  have hhol : ((NodedSurface.sigma Y).part U hU).d (ambMap (emC L) (fun y => B.a (pval hU y)) (fun y => B.u (pval hU y))) y v + 𝒜.aK (emC L (B.u (pval hU y))) (((NodedSurface.sigma Y).part U hU).d (ambMap (emC L) (fun y => B.a (pval hU y)) (fun y => B.u (pval hU y))) y (((NodedSurface.sigma Y).part U hU).j.J y v)) = 0 := by
    rw [← hdu]
    exact ambMap_holo 𝒜 hsm hy (h0 _ ((BuildingData.isTrivialCyl_congr (connectedComponent_eq hyU)).1 ht)) v
  have key := linA_eq_cr 𝒜 h hy' (ξ := fun z => S₁ z + X₁ z) hP v hhol
  have hval := hq y
  rw [EndFields.crFull_ev] at hval
  rw [hd, hdu, hf y hyΓ]
  refine (key.trans ?_)
  exact congrArg (fun T : E2 →L[ℝ] ℝ × (Fin N → ℝ) => T v) hval

end SFT
