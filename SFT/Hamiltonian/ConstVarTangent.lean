import SFT.Hamiltonian.ConstVarValue

/-!
# The fields of the variations: tangency, levels and constraints

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 9.

For a variation `u` of a chart let `w = D var(0) u` and let `ζ` be the element of the space of maps in `w`.
* `ChartData.aP_fld_var`: on the trivial cylinders the field of `ζ` is tangent to `ℝ × Q`;
* `ChartData.sum_fld_anchor`: the mean of its `ℝ`-component over the anchors of a floor is `0`;
* `ChartData.conL`, **`ChartData.conL_fld_var`**: at the additional points on the trivial cylinders the field satisfies the linearized constraints;
* `ChartData.exists_conL_eq`: the linearized constraints at such a point are onto on the tangent space.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem EndSystem.EndBundle SFT.Filler Perturbation.Change

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J}

/-- **The vectors which are fixed by the differential of the retraction onto `Q` are tangent to `Q`.** -/
theorem TargetProj.exists_tangent [CompactSpace Q] {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {L : BaseLoops B N} (R : TargetProj L) (q : Q) {w : RN N} (hw : fderiv ℝ R.toFun (L.emb q) w = w) :
    ∃ η : E, w = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN N) L.emb q : E →L[ℝ] RN N) η := by
  have : Nonempty Q := ⟨q⟩
  obtain ⟨O, π, hO, h1, h2, h3⟩ := exists_open_retraction (IsProperEmbedding.of_compactSpace L.smooth L.embedding.injective L.immersion)
  have hR : HasFDerivAt R.toFun (fderiv ℝ R.toFun (L.emb q)) (L.emb q) := (R.smooth.differentiable (by simp) _).hasFDerivAt
  have hπ : MDifferentiableAt 𝓘(ℝ, RN N) 𝓘(ℝ, E) π (R.toFun (L.emb q)) := by
    rw [R.apply_emb]; exact (h3.contMDiffAt (hO.mem_nhds (h1 q))).mdifferentiableAt (by simp)
  have e0 : π (R.toFun (L.emb q)) = q := by rw [R.apply_emb, h2]
  have hP := hπ.hasMFDerivAt.comp (I' := 𝓘(ℝ, RN N)) (L.emb q) hR.hasMFDerivAt
  have hE : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, RN N) L.emb (π (R.toFun (L.emb q))) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN N) L.emb (π (R.toFun (L.emb q)))) := ((L.smooth _).mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 := HasMFDerivAt.comp (I' := 𝓘(ℝ, E)) (f := fun y => π (R.toFun y)) (L.emb q) hE hP
  have h5 : R.toFun =ᶠ[𝓝 (L.emb q)] fun y => L.emb (π (R.toFun y)) := by
    filter_upwards [R.isOpen_nhd.mem_nhds (R.range_subset (mem_range_self q))] with y hy
    obtain ⟨q', hq'⟩ := R.mem_range y hy
    rw [← hq', h2]
  have h6 := (hR.hasMFDerivAt.mfderiv).symm.trans (h4.congr_of_eventuallyEq h5).mfderiv
  have h7 := congrArg (fun T : RN N →L[ℝ] RN N => T w) h6
  have h8 : ∃ η : E, w = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN N) L.emb (π (R.toFun (L.emb q))) : E →L[ℝ] RN N) η := ⟨_, hw.symm.trans h7⟩
  exact (congrArg (fun q' => ∃ η : E, w = (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN N) L.emb q' : E →L[ℝ] RN N) η) e0).mp h8

namespace ChartData

variable {X : ChartData δ}

variable (X) in
/-- The part of a parameter in the space of maps. -/
def zP : X.Sp 0 →L[ℝ] (ZSp δ X.hB X.N) 0 := ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.fst ℝ _ _

variable (X) in
/-- The derivative of the variations at `0`. -/
abbrev dVar : X.Var 0 →L[ℝ] X.Sp 0 := scDeriv (E := X.Var) (F := X.Sp) X.varDom X.var 0

variable (X) in
/-- **The field along the building** which belongs to a variation. -/
abbrev fldV (u : X.Var 0) : X.Srf.S → ℝ × (Fin X.N → ℝ) := fldA X.𝓕.𝔅 X.L X.v₀ (X.dVar u).1.2.2

/-- The derivative of the map at a point in the parameters. -/
theorem hasFDerivAt_mapOf_zP {y : X.Srf.S} (hy : y ∉ X.B.punct) : HasFDerivAt (fun p : X.Sp 0 => mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y) (derMap X.𝓕.𝔅 X.L X.v₀ y ∘L X.zP) (X.var 0) := by
  let _ := X.hB.fintypeFree
  have h1 : X.zP (X.var 0) = X.v₀ := by rw [X.var_zero]; rfl
  have h2 : HasFDerivAt (fun v => mapOf δ X.𝓕.𝔅 X.L X.hB v y) (derMap X.𝓕.𝔅 X.L X.v₀ y) (X.zP (X.var 0)) := by rw [h1]; exact hasFDerivAt_mapOf X.v₀ hy
  exact HasFDerivAt.comp (X.var 0) h2 X.zP.hasFDerivAt

theorem eventually_var_mem_O : ∀ᶠ u : X.Var 0 in 𝓝 0, X.var u ∈ X.O :=
  (show ∀ᶠ u in 𝓝 (0 : X.Var 0), u ∈ X.varDom from X.isOpen_varDom.mem_nhds X.zero_mem_varDom).mono fun _ h => X.var_mem h

/-- The map at the points of the cylinders has values in `ℝ × Q`. -/
theorem mapOf_cyl_mem_range {p : X.Sp 0} (hp : p ∈ X.O) (hr : ∀ m, p.1.1 m = 0) {y : X.Srf.S} (ht : X.B.IsTrivialCyl y) (hy : y ∉ X.B.punct) : (mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y).2 ∈ range X.L.emb := by
  have h1 := offGlued_of_trivialCyl (mem_glueDom hp) hr ht
  have h2 := glueAt_mem_range hp (X.𝓕.agrees_parO p) (ChartData.mem_dom_of_offGlued (mem_glueDom hp) h1) hy
  rwa [ChartData.glueAt_eq_mapOf (mem_glueDom hp) hr (X.𝓕.agrees_parO p) h1 hy] at h2

/-- **The fields of the variations are tangent to `ℝ × Q`** on the trivial cylinders. -/
theorem aP_fld_var [CompactSpace Q] (𝒜 : Ambient J (emC X.L)) (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) {y : X.Srf.S} (ht : X.B.IsTrivialCyl y) (hy : y ∉ X.B.punct) (u : X.Var 0) : 𝒜.aP (emC X.L (X.B.u y)) (X.fldV u y) = X.fldV u y := by
  have h1 := hasFDerivAt_mapOf_zP hy
  have e0 : (mapOf δ X.𝓕.𝔅 X.L X.hB (X.var 0).1.2.2 y).2 = X.L.emb (X.B.u y) := by rw [X.var_zero]; exact congrArg Prod.snd (X.h₀.1 y hy)
  have h2 : HasFDerivAt (fun p : X.Sp 0 => (mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y).2) (ContinuousLinearMap.snd ℝ ℝ (RN X.N) ∘L derMap X.𝓕.𝔅 X.L X.v₀ y ∘L X.zP) (X.var 0) := HasFDerivAt.comp (X.var 0) hasFDerivAt_snd h1
  have hR : HasFDerivAt X.R.toFun (fderiv ℝ X.R.toFun (X.L.emb (X.B.u y))) (mapOf δ X.𝓕.𝔅 X.L X.hB (X.var 0).1.2.2 y).2 := by rw [e0]; exact (X.R.smooth.differentiable (by simp) _).hasFDerivAt
  have h3 := HasFDerivAt.comp (g := X.R.toFun) (X.var 0) hR h2
  have h4 := clm_scDeriv_eq X.isOpen_varDom X.zero_mem_varDom X.isOpen_varDom X.zero_mem_varDom (X.isScSmooth_var h) (X.isScSmooth_var h) h3 h2 (eventually_var_mem_O.mono fun u hu => X.R.apply_of_mem (mapOf_cyl_mem_range hu (X.var_r u) ht hy)) u
  obtain ⟨η, hη⟩ := X.R.exists_tangent (X.B.u y) h4
  have h5 : X.fldV u y = Ambient.tv (emC X.L) (X.B.u y) (X.fldV u y).1 η := by
    refine Prod.ext rfl ?_
    have h6 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, Fin X.N → ℝ) (emC X.L) (X.B.u y) ((crdN X.N).toContinuousLinearMap ∘L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, RN X.N) X.L.emb (X.B.u y) : E →L[ℝ] RN X.N)) :=
      HasMFDerivAt.comp (I' := 𝓘(ℝ, RN X.N)) (X.B.u y) (crdN X.N).toContinuousLinearMap.hasFDerivAt.hasMFDerivAt ((X.L.smooth _).mdifferentiableAt (by simp)).hasMFDerivAt
    exact (congrArg (crdN X.N) hη).trans (congrArg (fun T : E →L[ℝ] Fin X.N → ℝ => T η) h6.mfderiv).symm
  rw [h5]
  exact 𝒜.aP_tv _ _

/-- **The mean of the `ℝ`-component over the anchors of a floor** is `0` for the fields of the variations. -/
theorem sum_fld_anchor (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) (i : Fin (X.B.top + 1)) (u : X.Var 0) : ∑ x ∈ X.A.Υ i, (X.fldV u x).1 = 0 := by
  have h1 : HasFDerivAt (fun p : X.Sp 0 => ∑ x ∈ X.A.Υ i, (mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 x).1) (∑ x ∈ X.A.Υ i, ContinuousLinearMap.fst ℝ ℝ (RN X.N) ∘L derMap X.𝓕.𝔅 X.L X.v₀ x ∘L X.zP) (X.var 0) :=
    HasFDerivAt.fun_sum fun x hx => HasFDerivAt.comp (X.var 0) hasFDerivAt_fst (hasFDerivAt_mapOf_zP (X.A.off i x hx))
  have h2 := clm_scDeriv_eq_zero X.isOpen_varDom X.zero_mem_varDom (X.isScSmooth_var h) h1 (c := ∑ x ∈ X.A.Υ i, (mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ x).1) (eventually_var_mem_O.mono fun u hu => by
    have h3 := congrFun (ChartData.level_eq hu) i
    exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (X.A.nonempty i)))) h3) u
  rw [_root_.sum_apply] at h2
  exact h2

/-! ## The linearized constraints -/

variable (X) in
/-- **The linearized constraint** at the additional point `z` of a trivial cylinder. -/
def conL (z : X.Srf.S) : ℝ × (Fin X.N → ℝ) →L[ℝ] ℝ × RN (X.K.type z).d :=
  (ContinuousLinearMap.fst ℝ ℝ (Fin X.N → ℝ)).prod ((X.K.type z).C.pr ∘L fderiv ℝ (X.K.type z).C.ψ (X.L.emb (X.B.u z)) ∘L (crdN X.N).symm.toContinuousLinearMap ∘L ContinuousLinearMap.snd ℝ ℝ (Fin X.N → ℝ))

/-- An additional point on a trivial cylinder has a constraint of the second kind. -/
theorem lev_of_cyl {z : X.Srf.S} (hz : z ∈ X.K.pts) (ht : X.B.IsTrivialCyl z) : ∃ r, (X.K.type z).lev = some r := by
  cases h : (X.K.type z).lev with
  | none => exact absurd ht ((X.con z hz).2.2.1.first h).1
  | some r => exact ⟨r, rfl⟩

/-- For such a point the constraints have two components. -/
theorem finrank_con {z : X.Srf.S} (hz : z ∈ X.K.pts) (ht : X.B.IsTrivialCyl z) : Module.finrank ℝ (ℝ × RN (X.K.type z).d) = 2 := by
  obtain ⟨r, hr⟩ := lev_of_cyl hz ht
  have h1 := (X.K.type z).codim
  rw [hr] at h1
  rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin, h1]
  rfl

theorem emb_mem_source {z : X.Srf.S} (hz : z ∈ X.K.pts) : X.L.emb (X.B.u z) ∈ (X.K.type z).C.ψ.source := by
  rw [← (X.con z hz).2.2.1.center]; exact (X.K.type z).C.center

/-- **The fields of the variations satisfy the linearized constraints.** -/
theorem conL_fld_var (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) {z : X.Srf.S} (hz : z ∈ X.K.pts) (ht : X.B.IsTrivialCyl z) (u : X.Var 0) : X.conL z (X.fldV u z) = 0 := by
  obtain ⟨r, hr⟩ := lev_of_cyl hz ht
  have hy : z ∉ X.B.punct := X.K.notMem_punct hz (X.K.self_mem hz)
  have h1 := hasFDerivAt_mapOf_zP hy
  have e0 : (mapOf δ X.𝓕.𝔅 X.L X.hB (X.var 0).1.2.2 z).2 = X.L.emb (X.B.u z) := by rw [X.var_zero]; exact congrArg Prod.snd (X.h₀.1 z hy)
  have h2 : HasFDerivAt (fun p : X.Sp 0 => (mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 z).2) (ContinuousLinearMap.snd ℝ ℝ (RN X.N) ∘L derMap X.𝓕.𝔅 X.L X.v₀ z ∘L X.zP) (X.var 0) := HasFDerivAt.comp (X.var 0) hasFDerivAt_snd h1
  have h2' : HasFDerivAt (fun p : X.Sp 0 => (mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 z).1) (ContinuousLinearMap.fst ℝ ℝ (RN X.N) ∘L derMap X.𝓕.𝔅 X.L X.v₀ z ∘L X.zP) (X.var 0) := HasFDerivAt.comp (X.var 0) hasFDerivAt_fst h1
  have hψ : HasFDerivAt (X.K.type z).C.ψ (fderiv ℝ (X.K.type z).C.ψ (X.L.emb (X.B.u z))) (mapOf δ X.𝓕.𝔅 X.L X.hB (X.var 0).1.2.2 z).2 := by
    rw [e0]
    exact (((X.K.type z).C.smooth.contDiffAt ((X.K.type z).C.ψ.open_source.mem_nhds (emb_mem_source hz))).differentiableAt (by simp)).hasFDerivAt
  have h3 := (X.K.type z).C.pr.hasFDerivAt.comp (X.var 0) (HasFDerivAt.comp (g := (X.K.type z).C.ψ) (X.var 0) hψ h2)
  have a1 := clm_scDeriv_eq_zero X.isOpen_varDom X.zero_mem_varDom (X.isScSmooth_var h) h3 (c := 0) (eventually_var_mem_O.mono fun u hu => (ChartData.sat_of_mem hu z hz).2.1) u
  have a2 := clm_scDeriv_eq_zero X.isOpen_varDom X.zero_mem_varDom (X.isScSmooth_var h) h2' (c := X.lam (flo X.hB z) + r) (eventually_var_mem_O.mono fun u hu => by
    have h4 := (ChartData.sat_of_mem hu z hz).2.2
    rw [ConstraintType.dev, hr] at h4
    have h5 : anchorLevel X.𝓕.𝔅 X.L X.hB X.A (X.var u).1.2.2 (flo X.hB z) = X.lam (flo X.hB z) := congrFun (ChartData.level_eq hu) _
    rw [h5] at h4
    change _ - _ - r = 0 at h4
    linarith) u
  refine Prod.ext a2 ?_
  refine Eq.trans ?_ a1
  exact congrArg (fun x => (X.K.type z).C.pr (fderiv ℝ (X.K.type z).C.ψ (X.L.emb (X.B.u z)) x)) ((crdN X.N).symm_apply_apply _)

/-- **The linearized constraints are onto** on the tangent space of `ℝ × Q`. -/
theorem exists_conL_eq (𝒜 : Ambient J (emC X.L)) (hl : ∀ m, (bld X.hB).IsLevel δ m) {z : X.Srf.S} (hz : z ∈ X.K.pts) (ht : X.B.IsTrivialCyl z) (c : ℝ × RN (X.K.type z).d) :
    ∃ ξ, 𝒜.aP (emC X.L (X.B.u z)) ξ = ξ ∧ X.conL z ξ = c := by
  obtain ⟨r, hr⟩ := lev_of_cyl hz ht
  have hs : z ∉ (endSystem δ X.hB).pts := fun h1 => (X.con z hz).1 (((mem_pts_iff X.hB).1 h1).elim (fun h => BuildingData.punct_subset_special h) fun h => Or.inr h)
  have hy : z ∉ X.B.punct := fun h1 => hs ((mem_pts_iff X.hB).2 (Or.inl h1))
  have hsm := (Building.isSmoothCylMap hl).smooth z hs
  have ha : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) X.B.a z := hsm.1.mdifferentiableAt (by simp)
  have hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) X.B.u z := hsm.2.mdifferentiableAt (by simp)
  obtain ⟨e, he⟩ := ((X.con z hz).2.2.1.second r hr).2.2.2 c
  refine ⟨X.Srf.d (ambMap (emC X.L) X.B.a X.B.u) z e, aP_d_ambMap 𝒜 ha hu e, ?_⟩
  have hA : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) (ambMap (emC X.L) X.B.a X.B.u) z := (hsm.1.prodMk_space (smooth_emb 𝒜 hsm.2)).mdifferentiableAt (by simp)
  have hψ : HasFDerivAt (X.K.type z).C.ψ (fderiv ℝ (X.K.type z).C.ψ (X.L.emb (X.B.u z))) (X.L.emb (X.B.u z)) :=
    (((X.K.type z).C.smooth.contDiffAt ((X.K.type z).C.ψ.open_source.mem_nhds (emb_mem_source hz))).differentiableAt (by simp)).hasFDerivAt
  let g : ℝ × (Fin X.N → ℝ) → ℝ × RN (X.K.type z).d := fun x => (x.1, (X.K.type z).C.pr ((X.K.type z).C.ψ ((crdN X.N).symm x.2)))
  have e1 : (crdN X.N).symm (ambMap (emC X.L) X.B.a X.B.u z).2 = X.L.emb (X.B.u z) := (crdN X.N).symm_apply_apply _
  have hg : HasFDerivAt g (X.conL z) (ambMap (emC X.L) X.B.a X.B.u z) := by
    have b1 : HasFDerivAt (fun x : ℝ × (Fin X.N → ℝ) => (crdN X.N).symm x.2) ((crdN X.N).symm.toContinuousLinearMap ∘L ContinuousLinearMap.snd ℝ ℝ (Fin X.N → ℝ)) (ambMap (emC X.L) X.B.a X.B.u z) := (crdN X.N).symm.toContinuousLinearMap.hasFDerivAt.comp _ hasFDerivAt_snd
    exact hasFDerivAt_fst.prodMk ((X.K.type z).C.pr.hasFDerivAt.comp _ (HasFDerivAt.comp (g := (X.K.type z).C.ψ) _ (e1.symm ▸ hψ) b1))
  have h1 := HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ × (Fin X.N → ℝ))) z hg.hasMFDerivAt hA.hasMFDerivAt
  have h2 : (fun x => (X.B.a x, (X.K.type z).H.h (X.B.u x))) =ᶠ[𝓝 z] g ∘ ambMap (emC X.L) X.B.a X.B.u := by
    have b1 : ContinuousAt (fun x => X.L.emb (X.B.u x)) z := X.L.smooth.continuous.continuousAt.comp hsm.2.continuousAt
    filter_upwards [b1.eventually ((X.K.type z).C.ψ.open_source.mem_nhds (emb_mem_source hz))] with x hx
    refine Prod.ext rfl ?_
    change _ = (X.K.type z).C.pr ((X.K.type z).C.ψ ((crdN X.N).symm (crdN X.N (X.L.emb (X.B.u x)))))
    rw [(crdN X.N).symm_apply_apply]
    exact ((X.K.type z).C.pr_emb _ hx).2.symm
  have h3 := (h1.congr_of_eventuallyEq h2).mfderiv
  exact (congrArg (fun T : E2 →L[ℝ] ℝ × RN (X.K.type z).d => T e) h3).symm.trans he

end ChartData

end SFT
