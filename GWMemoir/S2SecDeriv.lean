import GWMemoir.S2SecRec

/-!
# The derivative of a section read in the disc charts, at a nonconstant centre in a manifold

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, (4.2) (p. 102), §3.1
(p. 66).  For a smooth centre `u : S → Q` in a manifold `Q`, the disc `i` reads a section `η` in
the chart of `Q` at `u(z_i)`: `c_{i,k}(p) = e_k*(Γ_{u(y) → u(z_i)} η(y))`, `y = z_i(p)`
(`cU`).  The first-order part of the section `f_u` in the disc `i` is built from the partial
derivatives of `c_i`.  `GWMemoir.LinearCR` gives them for a constant centre in `Q = E`
(`rOp`, `isFormRep_rOp`); here the zeroth-order correction `∂_d β · c_{i,k}` is taken from the
reconstruction `rec` of `GWMemoir.S2SecRec`, which reads the other discs in the chart at
`u(z_i)`:

  `(R v)_{i,d,k} = ε_i⁻¹ (∂_d v_{i,k} - ∂_d β · rec_{i,k} v)`.

* `continuousAt_secAt`: a continuous section is continuous in the tangent coordinates of any
  chart containing `u` of the point; `continuous_cutU`: `β · c_{i,k}` is continuous on the strip
  for an atlas with discs in the charts;
* `DiscC1U`, `exists_discC1U`: a `C¹` representative of the block with `g = β · c_{i,k}` on the
  strip; `DiscC1U.cU_deriv`: on `r² < 1/8`, `c_{i,k}` is differentiable with
  `∂_d g = β ∂_d c_{i,k} + ∂_d β · c_{i,k}`;
* **`ruBlock_rep`**: for the blocks `v` of a continuous section `η`, `(R v)_{i,d,k}` is
  `β · ε_i⁻¹ ∂_d c_{i,k}` almost everywhere.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

lemma chiP_eq_one {p : ℝ × ℝ} (hp : p ∈ closedDisc) : chiP p = 1 :=
  Real.smoothTransition.one_of_one_le (by simp only [closedDisc, mem_ofPred_eq] at hp; linarith)

section Cont

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q}

/-- The tangent coordinate change `Γ_{q₀ → q}` at `q'` depends continuously on `q'` in the
common chart domain. -/
lemma continuousAt_tcc {q₀ q : Q} {q' : Q} (h0 : q' ∈ (extChartAt 𝓘(ℝ, E) q₀).source)
    (h : q' ∈ (extChartAt 𝓘(ℝ, E) q).source) :
    ContinuousAt (fun x => tangentCoordChange 𝓘(ℝ, E) q₀ q x) q' := by
  have hinst : IsManifold 𝓘(ℝ, E) (∞ + 1) Q := by
    have e : ((∞ : ℕ∞ω) + 1) = ∞ := by simp
    rw [e]; infer_instance
  have hF := contDiffOn_fderiv_coord_change (I := 𝓘(ℝ, E)) (n := ∞)
    ⟨chartAt E q₀, chart_mem_atlas E q₀⟩ ⟨chartAt E q, chart_mem_atlas E q⟩
  have hmem : extChartAt 𝓘(ℝ, E) q₀ q' ∈
      (((chartAt E q₀).extend 𝓘(ℝ, E)).symm ≫ (chartAt E q).extend 𝓘(ℝ, E)).source := by
    refine ⟨(extChartAt 𝓘(ℝ, E) q₀).map_source h0, ?_⟩
    change (extChartAt 𝓘(ℝ, E) q₀).symm (extChartAt 𝓘(ℝ, E) q₀ q') ∈
      (extChartAt 𝓘(ℝ, E) q).source
    rw [(extChartAt 𝓘(ℝ, E) q₀).left_inv h0]; exact h
  have hopen : IsOpen (((chartAt E q₀).extend 𝓘(ℝ, E)).symm ≫
      (chartAt E q).extend 𝓘(ℝ, E)).source := by
    change IsOpen ((extChartAt 𝓘(ℝ, E) q₀).target ∩
      (extChartAt 𝓘(ℝ, E) q₀).symm ⁻¹' (extChartAt 𝓘(ℝ, E) q).source)
    exact (continuousOn_extChartAt_symm q₀).isOpen_inter_preimage
      (isOpen_extChartAt_target q₀) (isOpen_extChartAt_source q)
  have hc := (hF.continuousOn.continuousAt (hopen.mem_nhds hmem)).comp
    (continuousAt_extChartAt' (I := 𝓘(ℝ, E)) h0)
  refine hc.congr (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, tangentCoordChange_def]
  rfl

/-- **A continuous section, read in a chart of `Q` containing `u(y₀)`, is continuous at `y₀`.** -/
lemma continuousAt_secAt (hcu : Continuous u) {η : Section E X} (hc : IsContSection u η)
    {z y₀ : X.S} (hy : u y₀ ∈ (extChartAt 𝓘(ℝ, E) (u z)).source) :
    ContinuousAt (secAt u z η) y₀ := by
  have hF := hc y₀
  have hM : ContinuousAt (fun y => tangentCoordChange 𝓘(ℝ, E) (u y₀) (u z) (u y)) y₀ :=
    (continuousAt_tcc (mem_extChartAt_source (u y₀)) hy).comp hcu.continuousAt
  have hev : ∀ᶠ y in 𝓝 y₀, u y ∈ (extChartAt 𝓘(ℝ, E) (u y₀)).source ∩
      (extChartAt 𝓘(ℝ, E) (u z)).source :=
    hcu.continuousAt.preimage_mem_nhds
      (((isOpen_extChartAt_source _).inter (isOpen_extChartAt_source _)).mem_nhds
        ⟨mem_extChartAt_source _, hy⟩)
  refine (hM.clm_apply hF).congr ?_
  filter_upwards [hev] with y hy'
  exact tangentCoordChange_comp ⟨⟨mem_extChartAt_source _, hy'.1⟩, hy'.2⟩

end Cont

section Disc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {u : X.S → Q}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {A : SectionAtlas (E := E) X u}
  (hA : DiscsInCharts A)

variable (A) in
/-- **The `k`-th coordinate of `η` in the disc `i`, read in the chart of `Q` at `u(z_i)`.** -/
def cU (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) (η : Section E X) (p : ℝ × ℝ) : ℝ :=
  crd k (secAt u (A.center i) η (X.discPt (A.center i) (A.ε i) p))

lemma discRep_eq_cU (i : Fin A.nd) (k : Fin (Module.finrank ℝ E)) (η : Section E X) :
    discRep A i k η = fun p => discCut p * cU A i k η p := rfl

include hT hu hA in
/-- `c_{i,k}` is continuous at the points of `r² ≤ 3/16`. -/
lemma continuousAt_cU {η : Section E X} (hc : IsContSection u η) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E)) {p : ℝ × ℝ} (hp : p ∈ KP) :
    ContinuousAt (cU A i k η) p :=
  (contDiff_crd k).continuous.continuousAt.comp
    ((continuousAt_secAt hu.continuous hc (hA i p hp)).comp
      (continuous_discPt hT _ _).continuousAt)

include hT hu hA in
/-- **`β · c_{i,k}` is continuous.** -/
lemma continuous_cutU {η : Section E X} (hc : IsContSection u η) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E)) : Continuous fun p => discCut p * cU A i k η p := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p ∈ closedDisc
  · exact continuous_discCut.continuousAt.mul
      (continuousAt_cU hT hu hA hc i k (closedDisc_sub_KP hp))
  · have hev : (fun _ => (0 : ℝ)) =ᶠ[𝓝 p] fun p => discCut p * cU A i k η p := by
      filter_upwards [isCompact_closedDisc.isClosed.isOpen_compl.mem_nhds hp] with p' hp'
      rw [discCut_eq_zero hp', zero_mul]
    exact continuousAt_const.congr hev

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

variable (A) in
/-- The data of a section of class `(3, δ₀)` in the disc `i`, coordinate `k`, read in the chart
of `Q` at `u(z_i)`: a continuous representative `g` of the block, `C¹` on the strip, its partial
derivatives `gd`, and `g = β · c_{i,k}` on the strip. -/
structure DiscC1U (v : (blocks A δ h0 hmono) 0) (η : Section E X) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E)) where
  g : ℝ × ℝ → ℝ
  gd : Fin 2 → ℝ × ℝ → ℝ
  cont_gd : ∀ d, Continuous (gd d)
  ae_gd : ∀ d, (H.val (dH δ h0 hmono d (v.1 (i, k))) : ℝ × ℝ → ℝ) =ᵐ[cyl] gd d
  deriv : ∀ x ∈ openStrip, HasFDerivAt g
    (gd 0 x • ContinuousLinearMap.fst ℝ ℝ ℝ + gd 1 x • ContinuousLinearMap.snd ℝ ℝ ℝ) x
  eq : EqOn g (fun p => discCut p * cU A i k η p) openStrip

include hT hu hA in
lemma exists_discC1U {η : Section E X} (hc : IsContSection u η)
    {v : (blocks A δ h0 hmono) 0} (hr : IsRep η v) (i : Fin A.nd)
    (k : Fin (Module.finrank ℝ E)) : Nonempty (DiscC1U A δ h0 hmono v η i k) := by
  obtain ⟨g, gs, gt, hg, hgs, hgt, hwg, hwgs, hwgt, hder⟩ := exists_C1_rep (v.1 (i, k))
  refine ⟨⟨g, ![gs, gt], fun d => ?_, fun d => ?_, hder, ?_⟩⟩
  · fin_cases d; exacts [hgs, hgt]
  · fin_cases d; exacts [hwgs, hwgt]
  · exact eqOn_strip_of_ae hg (continuous_cutU hT hu hA hc i k)
      (hwg.symm.trans (hr.1 i k))

variable {δ h0 hmono}

/-- On the disc `r² < 1/8` the coordinate `c_{i,k}` is differentiable, with
`∂_d g = β ∂_d c_{i,k} + ∂_d β · c_{i,k}`. -/
lemma DiscC1U.cU_deriv {v : (blocks A δ h0 hmono) 0} {η : Section E X} {i k}
    (D : DiscC1U A δ h0 hmono v η i k) {p : ℝ × ℝ} (hp : p ∈ discD) :
    DifferentiableAt ℝ (cU A i k η) p ∧ ∀ d,
      D.gd d p = discCut p * fderiv ℝ (cU A i k η) p (dir2 d) + dCut d p * cU A i k η p := by
  have hpS : p ∈ openStrip := discD_sub hp
  have hne : discCut p ≠ 0 := (discCut_pos hp).ne'
  have hcut : DifferentiableAt ℝ discCut p := contDiff_discCut.differentiable (by simp) p
  have hev : (fun p => D.g p * (discCut p)⁻¹) =ᶠ[𝓝 p] cU A i k η := by
    filter_upwards [isOpen_discD.mem_nhds hp] with p' hp'
    rw [D.eq (discD_sub hp'), mul_comm, ← mul_assoc, inv_mul_cancel₀ (discCut_pos hp').ne',
      one_mul]
  have hdiff : DifferentiableAt ℝ (cU A i k η) p :=
    ((D.deriv p hpS).differentiableAt.mul (hcut.inv hne)).congr_of_eventuallyEq hev.symm
  refine ⟨hdiff, fun d => ?_⟩
  have hev2 : (fun p => discCut p * cU A i k η p) =ᶠ[𝓝 p] D.g := by
    filter_upwards [isOpen_openStrip.mem_nhds hpS] with p' hp' using (D.eq hp').symm
  have h1 := (hcut.hasFDerivAt.mul hdiff.hasFDerivAt).congr_of_eventuallyEq hev2.symm
  have h2 := (D.deriv p hpS).unique h1
  have h3 : ![D.gd 0 p, D.gd 1 p] d = (discCut p • fderiv ℝ (cU A i k η) p +
      cU A i k η p • fderiv ℝ discCut p) (dir2 d) := by rw [← apply_dir2, h2]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul] at h3
  have e : D.gd d p = ![D.gd 0 p, D.gd 1 p] d := by fin_cases d <;> rfl
  rw [e, h3, dCut]
  ring

include hT in
/-- Outside the disc the partial derivatives of `g` vanish. -/
lemma DiscC1U.gd_eq_zero {v : (blocks A δ h0 hmono) 0} {η : Section E X} {i k}
    (D : DiscC1U A δ h0 hmono v η i k) {p : ℝ × ℝ} (hpS : p ∈ openStrip) (hp : p ∈ extD)
    (d : Fin 2) : D.gd d p = 0 := by
  have hev : (fun _ => (0 : ℝ)) =ᶠ[𝓝 p] D.g := by
    filter_upwards [(isOpen_openStrip.inter isOpen_extD).mem_nhds ⟨hpS, hp⟩] with p' hp'
    rw [D.eq hp'.1]
    dsimp only
    rw [discCut_eq_zero (not_mem_closedDisc_of_extD hp'.2), zero_mul]
  have h1 := ((hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) p).congr_of_eventuallyEq hev.symm)
  have h2 : ![D.gd 0 p, D.gd 1 p] d = (0 : ℝ × ℝ →L[ℝ] ℝ) (dir2 d) := by
    rw [← apply_dir2, (D.deriv p hpS).unique h1]
  simp only [_root_.zero_apply] at h2
  have e : D.gd d p = ![D.gd 0 p, D.gd 1 p] d := by fin_cases d <;> rfl
  rw [e, h2]

end Disc

/-! ## The operator `R` at a nonconstant centre -/

section Op

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {u : X.S → Q}
  (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u) {A : SectionAtlas (E := E) X u}
  (hA : DiscsInCharts A) (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

lemma tsupport_dCut_KP (d : Fin 2) : tsupport (dCut d) ⊆ idCC.K :=
  (tsupport_dCut_sub d).trans closedDisc_sub_KP

/-- The zeroth-order correction `∂_d β · rec_{i,k} v`. -/
def zuBlock (o : Ix A) : (blocks A δ h0 hmono) 0 →L[ℝ] H 2 (Neck.δ_nonneg δ h0 hmono 0) :=
  (idCC.op 2 (Neck.δ_nonneg δ h0 hmono 0) (contDiff_dCut o.2.1) (tsupport_dCut_KP o.2.1)
    (Neck.δ_nonneg δ h0 hmono 0)).comp ((incl32 δ h0 hmono).comp
      ((secProj δ h0 hmono (o.1, o.2.2)).comp (recOp hT hu hA G δ h0 hmono 0)))

/-- **The disc block `(i, d, k)` of `R` at a nonconstant centre**:
`ε_i⁻¹ (∂_d v_{i,k} - ∂_d β · rec_{i,k} v)`. -/
def ruBlock (o : Ix A) : (blocks A δ h0 hmono) 0 →L[ℝ] H 2 (Neck.δ_nonneg δ h0 hmono 0) :=
  (A.ε o.1)⁻¹ • ((dH δ h0 hmono o.2.1).comp (secProj δ h0 hmono (o.1, o.2.2)) -
    zuBlock hT hu hA G δ h0 hmono o)

lemma coeFn_ruBlock (v : (blocks A δ h0 hmono) 0) (o : Ix A) :
    (H.val (ruBlock hT hu hA G δ h0 hmono o v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      (A.ε o.1)⁻¹ * (H.val (dH δ h0 hmono o.2.1 (v.1 (o.1, o.2.2))) x -
        dCut o.2.1 x * H.val ((recOp hT hu hA G δ h0 hmono 0 v).1 (o.1, o.2.2)) x) := by
  have e : ruBlock hT hu hA G δ h0 hmono o v = (A.ε o.1)⁻¹ •
      (dH δ h0 hmono o.2.1 (v.1 (o.1, o.2.2)) - zuBlock hT hu hA G δ h0 hmono o v) := rfl
  have ez : H.val (zuBlock hT hu hA G δ h0 hmono o v) = idCC.compMul (dCut o.2.1)
      (H.val ((recOp hT hu hA G δ h0 hmono 0 v).1 (o.1, o.2.2))) :=
    ChartChange.val_op (contDiff_dCut o.2.1) (tsupport_dCut_KP o.2.1)
      (Neck.δ_nonneg δ h0 hmono 0) _
  rw [e]
  filter_upwards [val_smul_ae (A.ε o.1)⁻¹ (dH δ h0 hmono o.2.1 (v.1 (o.1, o.2.2)) -
      zuBlock hT hu hA G δ h0 hmono o v), val_sub_ae (dH δ h0 hmono o.2.1 (v.1 (o.1, o.2.2)))
      (zuBlock hT hu hA G δ h0 hmono o v),
    idCC.coeFn_compMul (contDiff_dCut o.2.1).continuous (tsupport_dCut_KP o.2.1)
      (H.val ((recOp hT hu hA G δ h0 hmono 0 v).1 (o.1, o.2.2)))] with x h1 h2 h3
  rw [h1, smul_eq_mul, h2, ez, h3]
  rfl

/-- **`R v` gives the derivatives of the chart coordinates**: for the blocks `v` of a continuous
section `η`, `(R v)_{i,d,k} = β · ε_i⁻¹ ∂_d c_{i,k}` almost everywhere, `c_{i,k}` the coordinates
of `η` in the chart of `Q` at `u(z_i)`. -/
theorem ruBlock_rep {η : Section E X} (hc : IsContSection u η) {v : (blocks A δ h0 hmono) 0}
    (hr : IsRep η v) (i : Fin A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E)) :
    (H.val (ruBlock hT hu hA G δ h0 hmono (i, d, k) v) : ℝ × ℝ → ℝ) =ᵐ[cyl] fun x =>
      discCut x * ((A.ε i)⁻¹ * fderiv ℝ (cU A i k η) x (dir2 d)) := by
  have D := (exists_discC1U hT hu hA δ h0 hmono hc hr i k).some
  filter_upwards [coeFn_ruBlock hT hu hA G δ h0 hmono v (i, d, k), D.ae_gd d,
    recOp_rep hT hu hA G δ h0 hmono hr i k, ae_disc_or_ext] with x h1 h2 h3 h4
  rw [h1, h2, h3]
  rcases h4 with ⟨hxS, hxD | hxE⟩
  · rw [(D.cU_deriv hxD).2 d, chiP_eq_one (discD_sub_closedDisc hxD)]
    simp only [cU]
    ring
  · have hcl := not_mem_closedDisc_of_extD hxE
    rw [D.gd_eq_zero hT hxS hxE d, dCut_eq_zero d hcl, discCut_eq_zero hcl]
    ring

end Op

end GWMemoir
