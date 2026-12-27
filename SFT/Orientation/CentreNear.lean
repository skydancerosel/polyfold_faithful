import SFT.Orientation.PointChoice
import SFT.Orientation.VariationsSum
import SFT.Invariance.ConstSphereDeriv

/-!
# Constraints and variations at the points near the centre of a chart

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §14.4 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, Definition 2.6 and Proposition 2.7.

`X` is a chart centred at a building with one floor and without nodes. At a point `p` of the chart the building is written on the surface of the centre, with the structure `j(v_p)` and the map `(a_p, u_p)`. Here are the transversality to the constraints and the variations of the domain at `p`, and it is proved that their orientations do not depend on `p` near the centre.

* `Orientation.eventually_conjOr_eq`: isomorphisms of spaces of finite dimension which are close to each other have the same effect on orientations.
* `DomainVar.ofGoodAt`, **`ChartData.varAt`**: the variations `v ↦ ∂_v j(v_p)`; `varAt_rot`: their complex structure is the multiplication by `i`, at every point of the chart.
* `ChartData.conDer`, `tan_at`: the linearized constraints `T_zS → N_z` at `p`; `continuousAt_conDer`: they depend continuously on the map, in the operator norm.
* **`CentreSetup.eventually_transversal`**, **`CentreSetup.eventually_conOr`**, **`CentreSetup.eventually_var`**: the statements in the variables of the chart.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

/-! ## 1. Isomorphisms which are close to each other -/

namespace Orientation

/-- **Isomorphisms of spaces of finite dimension which are close to each other** have the same effect on orientations. -/
theorem eventually_conjOr_eq {K K' : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] [NormedAddCommGroup K'] [NormedSpace ℝ K'] [FiniteDimensional ℝ K'] [CompleteSpace K']
    {P : Type*} {l : Filter P} {T : P → K →L[ℝ] K'} (A₀ : K ≃L[ℝ] K') (hT : Tendsto T l (𝓝 (A₀ : K →L[ℝ] K'))) :
    ∀ᶠ p in l, ∀ A : K ≃L[ℝ] K', (A : K →L[ℝ] K') = T p → ∀ κ : Or (Orientation.zK K),
      conjOr A (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv A) κ = conjOr A₀ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv A₀) κ := by
  have h1 : Tendsto (fun p => (A₀.symm : K' →L[ℝ] K) ∘L T p) l (𝓝 (ContinuousLinearMap.id ℝ K)) := by
    have h2 := ((ContinuousLinearMap.compL ℝ K K' K (A₀.symm : K' →L[ℝ] K)).continuous.tendsto _).comp hT
    have e : (ContinuousLinearMap.compL ℝ K K' K (A₀.symm : K' →L[ℝ] K)) (A₀ : K →L[ℝ] K') = ContinuousLinearMap.id ℝ K := ContinuousLinearMap.ext fun v => A₀.symm_apply_apply v
    rw [e] at h2; exact h2
  filter_upwards [h1.eventually (ball_mem_nhds _ one_pos)] with p hp A hA κ
  set g : K ≃L[ℝ] K := A.trans A₀.symm
  have hg : ‖ContinuousLinearMap.id ℝ K - (g : K →L[ℝ] K)‖ < 1 := by
    rw [norm_sub_rev, ← dist_eq_norm]
    have e : (g : K →L[ℝ] K) = (A₀.symm : K' →L[ℝ] K) ∘L T p := by rw [← hA]; rfl
    rw [e]; exact hp
  have hu : ∀ t : unitInterval, ‖(t : ℝ) • (ContinuousLinearMap.id ℝ K - (g : K →L[ℝ] K))‖ < 1 := fun t => by
    rw [norm_smul, Real.norm_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans_lt hg
  let G : unitInterval → K ≃L[ℝ] K := fun t => ContinuousLinearEquiv.unitsEquiv ℝ K (Units.oneSub ((t : ℝ) • (ContinuousLinearMap.id ℝ K - (g : K →L[ℝ] K))) (hu t))
  have hG : ∀ t, (G t : K →L[ℝ] K) = ContinuousLinearMap.id ℝ K - (t : ℝ) • (ContinuousLinearMap.id ℝ K - (g : K →L[ℝ] K)) := fun t => rfl
  have h3 := conjOr_of_path G (by simp_rw [hG]; fun_prop) (fun v => by
    have := congrArg (fun L : K →L[ℝ] K => L v) (hG 0)
    refine this.trans ?_
    simp) κ
  have h4 : ∀ v, G 1 v = A₀.symm (A v) := fun v => by
    have := congrArg (fun L : K →L[ℝ] K => L v) (hG 1)
    refine this.trans ?_
    simp [g]
  have h5 := conjOr_conjOr_congr (A := G 1) (Γ := ContinuousLinearEquiv.refl ℝ PUnit.{1}) (A' := A₀) (Γ' := ContinuousLinearEquiv.refl ℝ PUnit.{1}) (A'' := A) (Γ'' := ContinuousLinearEquiv.refl ℝ PUnit.{1})
    (zK_equiv (G 1)) (zK_equiv A₀) (zK_equiv A) (fun v => by rw [h4, A₀.apply_symm_apply]) (fun _ => rfl) κ
  rw [h3] at h5; exact h5.symm

/-- The complex orientation depends only on the complex structure. -/
theorem vcx_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] {J J' : V →L[ℝ] V} (e : J = J') (h : ∀ v, J (J v) = -v) (h' : ∀ v, J' (J' v) = -v) : vcx h = vcx h' := by
  subst e; rfl

end Orientation

namespace DomainVar

variable {L : Type} {α : MarkedSurface L} (𝔡 : GoodDeformation α) {v₀ : 𝔡.E} (hv : v₀ ∈ 𝔡.V)

/-- **The variations of a good deformation** at a parameter `v₀`. -/
def ofGoodAt : DomainVar (𝔡.j v₀) α.Z 𝔡.E where
  A :=
    { toFun := fun e => KSfield 𝔡.j (𝔡.smooth v₀ hv) e
      map_add' := fun e e' => Omega01.ext fun x w => by
        rw [Omega01.add_apply, KSfield_apply, KSfield_apply, KSfield_apply, map_add]; rfl
      map_smul' := fun r e => by
        rw [RingHom.id_apply]
        refine Omega01.ext fun x w => ?_
        rw [val_smul, KSfield_apply, map_smul]; rfl }
  off v x hx := by
    obtain ⟨U, h1, h2, h3⟩ := 𝔡.constant
    filter_upwards [h1.mem_nhds (h2 hx)] with y hy
    change fderiv ℝ (fun v => (𝔡.j v).J y) v₀ v = 0
    have e : (fun v => (𝔡.j v).J y) =ᶠ[𝓝 v₀] fun _ => α.X.j.J y := by
      filter_upwards [𝔡.isOpen_V.mem_nhds hv] with v hv using h3 v hv y hy
    rw [e.fderiv_eq, fderiv_const_apply]; rfl
  bij := 𝔡.effective v₀ hv

theorem ofGoodAt_val (e : 𝔡.E) (x : α.X.S) : ((ofGoodAt 𝔡 hv).A e).val x = fderiv ℝ (fun v => (𝔡.j v).J x) v₀ e := rfl

/-- Their complex structure is the multiplication by `i`, if the deformation is strongly complex. -/
theorem ofGoodAt_rot (h𝔡 : 𝔡.IsStronglyComplex) (e : 𝔡.E) : (ofGoodAt 𝔡 hv).rot e = Complex.I • e := by
  refine (ofGoodAt 𝔡 hv).cls.injective ?_
  rw [cls_rot, cls_apply, cls_apply, ← mk_smul]
  exact congrArg _ (h𝔡 v₀ hv e).symm

end DomainVar

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] ChartData.decEnds ChartData.finEnds ChartData.finPtEnds ChartData.decPtEnds Perturbation.marksFintype

namespace ChartData

variable {X : ChartData δ}

/-! ## 2. The variations at the points of a chart -/

/-- The structures `j(v)` are smooth in `v` at the points of the chart. -/
theorem smoothJ_strJ {p : X.Sp 0} (hp : p ∈ X.O) : SmoothJ X.strJ p.2 :=
  smoothFamilyAt_sigma (A := fun c (v : X.VS) => ((X.𝓕.S.G c).𝔡.j (v c)).J) fun c y => by
    have h4 : ContMDiffAt (𝓘(ℝ, X.VS).prod 𝓘(ℝ, E2)) (𝓘(ℝ, (X.𝓕.S.G c).𝔡.E).prod 𝓘(ℝ, E2)) ∞ (fun z : X.VS × (X.Y c).S => (z.1 c, z.2)) (p.2, y) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun c => (X.𝓕.S.G c).𝔡.E) c).contMDiff.contMDiffAt.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd
    exact ContMDiffAt.comp (p.2, y) ((X.𝓕.S.G c).𝔡.smooth (p.2 c) (mem_V hp c) y) h4

/-- The variations of one piece at the point `p`. -/
def pieceVarAt {p : X.Sp 0} (hp : p ∈ X.O) (c : X.I) : DomainVar (withJ (X.Y c) ((X.𝓕.S.G c).𝔡.j (p.2 c))).j (markedPieces X.B X.P c).Z (X.𝓕.S.G c).𝔡.E :=
  DomainVar.ofGoodAt (X.𝓕.S.G c).𝔡 (mem_V hp c)

/-- **The variations of the domain at the point `p`**: `v ↦ ∂_v j(v_p)`. -/
def varAt {p : X.Sp 0} (hp : p ∈ X.O) : DomainVar (X.strJ p.2) {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar :=
  DomainVar.sigma (Y := fun c => withJ (X.Y c) ((X.𝓕.S.G c).𝔡.j (p.2 c))) (pieceVarAt hp)

/-- They are the derivatives of the structures `j(v)`. -/
theorem varAt_eq {p : X.Sp 0} (hp : p ∈ X.O) (hs : SmoothJ X.strJ p.2) (e : X.𝓕.DefPar) : (varAt hp).A e = KSfield X.strJ hs e := Omega01.ext fun x w => by
  have h1 : ((varAt hp).A e).val x = fderiv ℝ (fun v => ((X.𝓕.S.G x.1).𝔡.j v).J x.2) (p.2 x.1) (e x.1) :=
    DomainVar.sumΩ_val (Y := fun c => withJ (X.Y c) ((X.𝓕.S.G c).𝔡.j (p.2 c))) (fun c => (pieceVarAt hp c).A (e c)) x
  have h2 : HasFDerivAt (fun v : X.VS => (X.strJ v).J x) (fderiv ℝ (fun v => ((X.𝓕.S.G x.1).𝔡.j v).J x.2) (p.2 x.1) ∘L ContinuousLinearMap.proj (R := ℝ) (φ := fun c => (X.𝓕.S.G c).𝔡.E) x.1) p.2 :=
    HasFDerivAt.comp (g := fun v => ((X.𝓕.S.G x.1).𝔡.j v).J x.2) p.2 (((SmoothFamilyAt.contDiffAt ((X.𝓕.S.G x.1).𝔡.smooth _ (mem_V hp x.1)) x.2).differentiableAt (by simp)).hasFDerivAt) (ContinuousLinearMap.proj (R := ℝ) (φ := fun c => (X.𝓕.S.G c).𝔡.E) x.1).hasFDerivAt
  rw [h1, KSfield_apply, h2.fderiv]; rfl

/-- **The complex structure of the variations is the multiplication by `i`**, at every point of the chart. -/
theorem varAt_rot {p : X.Sp 0} (hp : p ∈ X.O) (e : X.𝓕.DefPar) (c : X.I) : (varAt hp).rot e c = Complex.I • e c := by
  refine (rot_sigma (Y := fun c => withJ (X.Y c) ((X.𝓕.S.G c).𝔡.j (p.2 c))) (pieceVarAt hp) e c).trans ?_
  exact DomainVar.ofGoodAt_rot _ (mem_V hp c) (X.𝓕.complex c) (e c)

/-- **The complex orientation of the variations is the same at all points of the chart.** -/
theorem vcx_varAt {p p' : X.Sp 0} (hp : p ∈ X.O) (hp' : p' ∈ X.O) : vcx (varAt hp).rot_rot = vcx (varAt hp').rot_rot :=
  vcx_congr (ContinuousLinearMap.ext fun e => funext fun c => (varAt_rot hp e c).trans (varAt_rot hp' e c).symm) _ _

/-! ## 3. The map at the points of a chart with one floor and without nodes -/

section Map

variable [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)] [IsEmpty (IfacePair X.B)]

/-- No point lies in a disc of a glued pair. -/
theorem offGlued_one (x : (GSp δ X.hB X.N) 0) (y : X.Srf.S) : OffGlued X.𝓕.𝔅 x y := fun j => isEmptyElim j

/-- **The map `(a_p, u_p)`** is the map of the parameters. -/
theorem mapOf_eq_at {p : X.Sp 0} (hp : p ∈ X.O) {y : X.Srf.S} (hy : y ∉ X.B.punct) : mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y = (aAt hp y, X.L.emb (uAt hp y)) := by
  have hd := mem_dom_of_offGlued (mem_glueDom hp) (offGlued_one p.1 y)
  have h1 := glueAt_eq_mapOf (mem_glueDom hp) (fun m => isEmptyElim m) (X.𝓕.agrees_parO p) (offGlued_one p.1 y) hy
  rw [← h1]
  exact Prod.ext rfl (emb_glued hp hd hy).symm

/-- `a_p` and `u_p` are differentiable off the punctures. -/
theorem mdiff_at {p : X.Sp 0} (hp : p ∈ X.O) {y : X.Srf.S} (hy : y ∉ X.B.punct) :
    MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) (aAt hp) y ∧ MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) (uAt hp) y := by
  have hd := mem_dom_of_offGlued (mem_glueDom hp) (offGlued_one p.1 y)
  have h1 := MultiDisks.mdifferentiableAt_proj (X.𝓕.agrees_parO p) hd
  have h2 : pr p y ∉ (glued p hp).data.punct := fun h => hy ((glueBuilding_mem_punct (mem_glueDom hp) hd).1 h)
  have h3 : pr p y ∉ (glued p hp).dom.nodalPts := fun h => by
    obtain ⟨z, hz, -⟩ := (MultiDisks.mem_nodalPts_glued _).1 h
    exact eq_empty_iff_forall_notMem.1 X.nodalPts_eq_empty z hz
  exact ⟨((isBuilding hp).contMDiffAt_a le_rfl h2 h3 |>.mdifferentiableAt one_ne_zero).comp y h1, ((isBuilding hp).contMDiffAt_u le_rfl h2 h3 |>.mdifferentiableAt one_ne_zero).comp y h1⟩

end Map

/-! ## 4. The linearized constraints -/

section Tan

variable (𝒜 : Ambient J (emC X.L))

include 𝒜 in
/-- The equation of the constraint at `z`, as a function on the ambient space. -/
theorem exists_conExt (z : X.K.pts) : ∃ g : (Fin X.N → ℝ) → RN (X.K.type z).d, ContDiff ℝ ∞ g ∧ ∀ q, g (emC X.L q) = (X.K.type z).H.h q :=
  exists_contDiff_extension 𝒜.emb (X.K.type z).H.smooth

/-- The values of the constraint at `z` of a point of the ambient space. -/
def conVal (z : X.K.pts) (w : ℝ × RN X.N) : RN (X.K.type z).d × (Fin (levN X z) → ℝ) := ((exists_conExt 𝒜 z).choose (crdN X.N w.2), fun _ => w.1)

theorem contDiff_conVal (z : X.K.pts) : ContDiff ℝ ∞ (conVal 𝒜 z) :=
  ((exists_conExt 𝒜 z).choose_spec.1.comp ((crdN X.N).contDiff.comp contDiff_snd)).prodMk (contDiff_pi.2 fun _ => contDiff_fst)

theorem conVal_emb (z : X.K.pts) (r : ℝ) (q : Q) : conVal 𝒜 z (r, X.L.emb q) = ((X.K.type z).H.h q, fun _ => r) := Prod.ext ((exists_conExt 𝒜 z).choose_spec.2 q) rfl

/-- These values near `z`, for the map with the parameter `v`. -/
def conRead (z : X.K.pts) (q : (ZSp δ X.hB X.N) 0 × E2) : RN (X.K.type z).d × (Fin (levN X z) → ℝ) :=
  conVal 𝒜 z (mapOf δ X.𝓕.𝔅 X.L X.hB q.1 ⟨z.1.1, (chartAt (H := E2) (M := (X.Y z.1.1).S) z.1.2).symm q.2⟩)

/-- The derivative in the direction of the surface. -/
def conDer (z : X.K.pts) (v : (ZSp δ X.hB X.N) 0) : E2 →L[ℝ] RN (X.K.type z).d × (Fin (levN X z) → ℝ) :=
  fderiv ℝ (conRead 𝒜 z) (v, chartAt (H := E2) (M := (X.Y z.1.1).S) z.1.2 z.1.2) ∘L .inr ℝ _ E2

/-- They are of class `C¹` in the map and in the point. -/
theorem contDiffAt_conRead (z : X.K.pts) (v : (ZSp δ X.hB X.N) 0) : ContDiffAt ℝ 1 (conRead 𝒜 z) (v, chartAt (H := E2) (M := (X.Y z.1.1).S) z.1.2 z.1.2) := by
  set e₀ := chartAt (H := E2) (M := (X.Y z.1.1).S) z.1.2 z.1.2 with he₀
  have e1 : (⟨z.1.1, (chartAt (H := E2) (M := (X.Y z.1.1).S) z.1.2).symm e₀⟩ : (NodedSurface.sigma X.Y).S) = z.1 := congrArg (Sigma.mk z.1.1) ((chartAt (H := E2) (M := (X.Y z.1.1).S) z.1.2).left_inv (mem_chart_source E2 _))
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt (H := E2) (M := (X.Y z.1.1).S) z.1.2).symm e₀ :=
    (contMDiffOn_chart_symm _ (mem_chart_target E2 _)).contMDiffAt ((chartAt (H := E2) (M := (X.Y z.1.1).S) z.1.2).open_target.mem_nhds (mem_chart_target E2 _))
  have h2 : ContMDiffAt 𝓘(ℝ, (ZSp δ X.hB X.N) 0 × E2) 𝓘(ℝ, E2) ((0 : ℕ) + 1)
      (fun q : (ZSp δ X.hB X.N) 0 × E2 => (⟨z.1.1, (chartAt (H := E2) (M := (X.Y z.1.1).S) z.1.2).symm q.2⟩ : (NodedSurface.sigma X.Y).S)) (v, e₀) :=
    (BuildingFamily.contMDiff_sigmaMk' z.1.1).contMDiffAt.comp _ ((h1.comp (f := fun q : (ZSp δ X.hB X.N) 0 × E2 => q.2) (v, e₀) contDiff_snd.contDiffAt.contMDiffAt).of_le (by simp))
  have h4 := contDiffAt_mapOf_comp X.hB X.𝓕.𝔅 X.L 0 (v := fun q : (ZSp δ X.hB X.N) 0 × E2 => q.1) (p₀ := (v, e₀)) contDiff_fst.contDiffAt h2 (by rw [e1]; exact X.𝓕.mem_off X.K z X.hB)
  rw [Nat.cast_zero, zero_add] at h4
  exact ((contDiff_conVal 𝒜 z).of_le (by simp)).contDiffAt.comp _ h4

/-- It depends continuously on the map. -/
theorem continuousAt_conDer (z : X.K.pts) (v : (ZSp δ X.hB X.N) 0) : ContinuousAt (conDer 𝒜 z) v := by
  have h1 : ContinuousAt (fderiv ℝ (conRead 𝒜 z)) (v, chartAt (H := E2) (M := (X.Y z.1.1).S) z.1.2 z.1.2) := (contDiffAt_conRead 𝒜 z v).continuousAt_fderiv one_ne_zero
  have h2 : ContinuousAt (fun v' : (ZSp δ X.hB X.N) 0 => (v', chartAt (H := E2) (M := (X.Y z.1.1).S) z.1.2 z.1.2)) v := (continuous_id.prodMk continuous_const).continuousAt
  exact (ContinuousAt.comp (f := fun v' : (ZSp δ X.hB X.N) 0 => (v', chartAt (H := E2) (M := (X.Y z.1.1).S) z.1.2 z.1.2)) h1 h2).clm_comp continuousAt_const

/-- **The linearized constraint `T_zS → N_z`** of a map `(a, u)` which has near `z` the values of the map with the parameter `v`. -/
theorem trL_d_eq (z : X.K.pts) {v : (ZSp δ X.hB X.N) 0} {a : X.Srf.S → ℝ} {u : X.Srf.S → Q} (ha : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a z.1) (hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u z.1)
    (hv : ∀ᶠ y in 𝓝 z.1, mapOf δ X.𝓕.𝔅 X.L X.hB v y = (a y, X.L.emb (u y))) :
    (((trL 𝒜.emb (X.K.type z).H (u z)).comp (ContinuousLinearMap.snd ℝ ℝ (Fin X.N → ℝ))).prod (ContinuousLinearMap.pi fun _ : Fin (levN X z) => ContinuousLinearMap.fst ℝ ℝ (Fin X.N → ℝ))) ∘L (X.Srf.d (ambMap (emC X.L) a u) z.1 : E2 →L[ℝ] ℝ × (Fin X.N → ℝ)) =
      conDer 𝒜 z v := by
  let k : X.Srf.S → RN (X.K.type z).d × (Fin (levN X z) → ℝ) := fun y => ((X.K.type z).H.h (u y), fun _ => a y)
  let Du : E2 →L[ℝ] E := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E) u z.1
  let Da : E2 →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) a z.1
  have hq : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, RN (X.K.type z).d) (fun y => (X.K.type z).H.h (u y)) z.1 ((X.K.type z).H.der (u z) ∘L Du) := ((X.K.type z).H.hasMFDerivAt (u z)).comp (z : X.Srf.S) hu.hasMFDerivAt
  have hp : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, Fin (levN X z) → ℝ) (fun y => fun _ : Fin (levN X z) => a y) z.1 ((ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ) ∘L Da) :=
    HasMFDerivAt.comp (I' := 𝓘(ℝ, ℝ)) (g := fun r : ℝ => fun _ : Fin (levN X z) => r) z.1 (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.hasMFDerivAt ha.hasMFDerivAt
  have hk : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, RN (X.K.type z).d × (Fin (levN X z) → ℝ)) k z.1 (((X.K.type z).H.der (u z) ∘L Du).prod ((ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ) ∘L Da)) :=
    ⟨hq.1.prodMk hp.1, hq.2.prodMk hp.2⟩
  have h1 : HasFDerivAt (fun e : E2 => conRead 𝒜 z (v, e)) (conDer 𝒜 z v) (chartAt (H := E2) (M := (X.Y z.1.1).S) z.1.2 z.1.2) :=
    HasFDerivAt.comp (g := conRead 𝒜 z) (f := fun e : E2 => (v, e)) _ ((contDiffAt_conRead 𝒜 z v).differentiableAt one_ne_zero).hasFDerivAt (hasFDerivAt_prodMk_right v _)
  have h2 := BuildingFamily.hasFDerivAt_chart (k := k) (c := z.1.1) (x := z.1.2) hk.mdifferentiableAt
  have hc : Tendsto (fun e : E2 => (⟨z.1.1, (chartAt (H := E2) (M := (X.Y z.1.1).S) z.1.2).symm e⟩ : (NodedSurface.sigma X.Y).S)) (𝓝 (chartAt (H := E2) (M := (X.Y z.1.1).S) z.1.2 z.1.2)) (𝓝 z.1) := by
    have h3 := ContinuousAt.comp (f := (chartAt (H := E2) (M := (X.Y z.1.1).S) z.1.2).symm) (BuildingFamily.contMDiff_sigmaMk' (k := ∞) z.1.1).continuous.continuousAt ((chartAt (H := E2) (M := (X.Y z.1.1).S) z.1.2).continuousAt_symm (mem_chart_target E2 z.1.2))
    have e1 : (⟨z.1.1, (chartAt (H := E2) (M := (X.Y z.1.1).S) z.1.2).symm (chartAt (H := E2) (M := (X.Y z.1.1).S) z.1.2 z.1.2)⟩ : (NodedSurface.sigma X.Y).S) = z.1 := congrArg (Sigma.mk z.1.1) ((chartAt (H := E2) (M := (X.Y z.1.1).S) z.1.2).left_inv (mem_chart_source E2 _))
    rw [ContinuousAt, comp_apply, e1] at h3; exact h3
  have h4 : (fun e : E2 => conRead 𝒜 z (v, e)) =ᶠ[𝓝 (chartAt (H := E2) (M := (X.Y z.1.1).S) z.1.2 z.1.2)] fun e => k ⟨z.1.1, (chartAt (H := E2) (M := (X.Y z.1.1).S) z.1.2).symm e⟩ := by
    filter_upwards [hc.eventually hv] with e he
    exact (congrArg (conVal 𝒜 z) he).trans (conVal_emb 𝒜 z _ _)
  have h5 : conDer 𝒜 z v = _ := h1.unique (h2.congr_of_eventuallyEq h4)
  rw [h5]
  refine ContinuousLinearMap.ext fun w => ?_
  refine Eq.trans ?_ (congrArg (fun T : E2 →L[ℝ] RN (X.K.type z).d × (Fin (levN X z) → ℝ) => T w) hk.mfderiv).symm
  change ((trL 𝒜.emb (X.K.type z).H (u z)) (X.Srf.d (ambMap (emC X.L) a u) z.1 w).2, fun _ : Fin (levN X z) => (X.Srf.d (ambMap (emC X.L) a u) z.1 w).1) = _
  rw [d_ambMap_eq 𝒜 ha hu w]
  exact Prod.ext (trL_tan 𝒜.emb _ _ _) rfl

/-- At the centre. -/
theorem tan_centre (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) (z : X.K.pts) : (X.pointCon 𝒜).tan (emC X.L) X.B.a X.B.u z = conDer 𝒜 z X.v₀ := by
  have hs := h.smooth _ (con_notMem_pts z.2)
  refine trL_d_eq 𝒜 z (hs.1.mdifferentiableAt (by simp)) (hs.2.mdifferentiableAt (by simp)) ?_
  filter_upwards [X.hB.finite_punct.isClosed.isOpen_compl.mem_nhds fun h1 => con_notMem_pts z.2 ((mem_pts_iff X.hB).2 (Or.inl h1))] with y hy using X.h₀.1 y hy

section One

variable [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)] [IsEmpty (IfacePair X.B)]

/-- At the points of the chart. -/
theorem tan_at {p : X.Sp 0} (hp : p ∈ X.O) (z : X.K.pts) : PointCon.tan (W := X.ptEnds p.2) (𝓁 := X.floorLevAt p.2) (emC X.L) (aAt hp) (uAt hp) (pointConAt hp 𝒜) z = conDer 𝒜 z p.1.2.2 := by
  have hz : z.1 ∉ X.B.punct := fun h1 => con_notMem_pts z.2 ((mem_pts_iff X.hB).2 (Or.inl h1))
  refine trL_d_eq 𝒜 z (mdiff_at hp hz).1 (mdiff_at hp hz).2 ?_
  filter_upwards [X.hB.finite_punct.isClosed.isOpen_compl.mem_nhds hz] with y hy using mapOf_eq_at hp hy

theorem tendsto_conDer (z : X.K.pts) : Tendsto (fun p : X.Sp 0 => conDer 𝒜 z p.1.2.2) (𝓝 X.center) (𝓝 (conDer 𝒜 z X.v₀)) :=
  (continuousAt_conDer 𝒜 z X.v₀).tendsto.comp ((continuous_snd.comp (continuous_snd.comp continuous_fst)).tendsto X.center)

/-- **Transversality is an open condition**: the map `(a_p, u_p)` is transversal to the constraints for all `p` near the centre. -/
theorem eventually_transversal_at (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) : ∀ᶠ p in 𝓝 X.center, ∀ hp : p ∈ X.O,
    PointCon.IsTransversal (W := X.ptEnds p.2) (𝓁 := X.floorLevAt p.2) (emC X.L) (aAt hp) (uAt hp) (pointConAt hp 𝒜) := by
  have h1 : ∀ z : X.K.pts, ∀ᶠ p : X.Sp 0 in 𝓝 X.center, Bijective (conDer 𝒜 z p.1.2.2) := fun z => by
    have h2 : Bijective (conDer 𝒜 z X.v₀) := tan_centre 𝒜 h z ▸ X.pointCon_isTransversal 𝒜 h z
    let A : E2 ≃L[ℝ] RN (X.K.type z).d × (Fin (levN X z) → ℝ) := (LinearEquiv.ofBijective (conDer 𝒜 z X.v₀ : E2 →ₗ[ℝ] _) h2).toContinuousLinearEquiv
    have h3 : (A : E2 →L[ℝ] _) = conDer 𝒜 z X.v₀ := ContinuousLinearMap.ext fun _ => rfl
    filter_upwards [(tendsto_conDer 𝒜 z).eventually (by rw [← h3]; exact A.nhds)] with p hp
    obtain ⟨B, hB⟩ := hp
    exact hB ▸ B.bijective
  filter_upwards [eventually_all.2 h1] with p hp hpO z
  rw [tan_at 𝒜 hpO z]; exact hp z

omit [IsEmpty (Fin X.B.top)] [IsEmpty (FloorNode X.B)] [IsEmpty (IfacePair X.B)] in
/-- The structures `j(v)` are equal to `j` at the additional points. -/
theorem strJ_con {p : X.Sp 0} (hp : p ∈ X.O) (z : X.K.pts) : (X.strJ p.2).J z.1 = X.Srf.j.J z.1 := by
  obtain ⟨U, -, h2, h3⟩ := (X.𝓕.S.G z.1.1).𝔡.constant
  exact h3 _ (mem_V hp z.1.1) _ (h2 (mem_marked_iff.2 (Or.inr (X.pts_eq.subset z.2))))

/-- **The orientation of the values of the constraints is the same for all points near the centre.** -/
theorem eventually_conOr_at (h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u) : ∀ᶠ p in 𝓝 X.center, ∀ (hp : p ∈ X.O)
    (ht : PointCon.IsTransversal (W := X.ptEnds p.2) (𝓁 := X.floorLevAt p.2) (emC X.L) (aAt hp) (uAt hp) (pointConAt hp 𝒜)), (pointConAt hp 𝒜).conOr ht = (X.pointCon 𝒜).conOr (X.pointCon_isTransversal 𝒜 h) := by
  classical
  let G : (∀ z : X.K.pts, E2 →L[ℝ] RN (X.K.type z).d × (Fin (levN X z) → ℝ)) → (X.K.pts → E2) →L[ℝ] (∀ z : X.K.pts, RN (X.K.type z).d × (Fin (levN X z) → ℝ)) :=
    fun T => ∑ z, ContinuousLinearMap.single ℝ (fun z : X.K.pts => RN (X.K.type z).d × (Fin (levN X z) → ℝ)) z ∘L T z ∘L ContinuousLinearMap.proj z
  have hG : ∀ T v z, G T v z = T z (v z) := fun T v z => by
    have e : G T v = ∑ b, Pi.single b (T b (v b)) := by simp only [G, _root_.sum_apply]; rfl
    rw [e, Finset.sum_apply, Finset.sum_eq_single z (fun b _ hb => Pi.single_eq_of_ne hb.symm _) fun h => absurd (Finset.mem_univ z) h, Pi.single_eq_same]
  have hGc : Continuous G := continuous_finsetSum _ fun z _ => continuous_const.clm_comp ((continuous_apply z).clm_comp continuous_const)
  let A₀ := (X.pointCon 𝒜).tanE (X.pointCon_isTransversal 𝒜 h)
  have hT : Tendsto (fun p : X.Sp 0 => G fun z => conDer 𝒜 z p.1.2.2) (𝓝 X.center) (𝓝 (A₀ : (X.K.pts → E2) →L[ℝ] _)) := by
    have e : (A₀ : (X.K.pts → E2) →L[ℝ] _) = G fun z => conDer 𝒜 z X.v₀ := ContinuousLinearMap.ext fun v => funext fun z =>
      (congrArg (fun L : E2 →L[ℝ] RN (X.K.type z).d × (Fin (levN X z) → ℝ) => L (v z)) (tan_centre 𝒜 h z)).trans (hG (fun z => conDer 𝒜 z X.v₀) v z).symm
    rw [e]
    exact (hGc.tendsto _).comp (tendsto_pi_nhds.2 fun z => tendsto_conDer 𝒜 z)
  filter_upwards [eventually_conjOr_eq A₀ hT] with p hp hpO ht
  have e1 : ((pointConAt hpO 𝒜).tanE ht : (X.K.pts → E2) →L[ℝ] _) = G fun z => conDer 𝒜 z p.1.2.2 := ContinuousLinearMap.ext fun v => funext fun z =>
    (congrArg (fun L : E2 →L[ℝ] RN (X.K.type z).d × (Fin (levN X z) → ℝ) => L (v z)) (tan_at 𝒜 hpO z)).trans (hG (fun z => conDer 𝒜 z p.1.2.2) v z).symm
  have e2 : vcx (tanRot_sq (pointConAt hpO 𝒜).pt) = vcx (tanRot_sq (X.pointCon 𝒜).pt) := vcx_congr (ContinuousLinearMap.ext fun v => funext fun z => congrArg (fun L : E2 →L[ℝ] E2 => L (v z)) (strJ_con hpO z)) _ _
  exact (hp _ e1 _).trans (congrArg _ e2)

end One

end Tan

end ChartData

/-! ## 5. The points near the centre in the variables of the chart -/

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q}

namespace CentreSetup

variable {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} (S : CentreSetup a 𝔉 bp hx)

/-- Near the centre the variables of the chart give points of the chart, and `p ↦ S.pt p` is continuous at the centre. -/
theorem tendsto_pt : Tendsto S.pt (𝓝 (kcen S.T.i.X S.𝒜 S.h)) (𝓝[S.T.i.X.O] S.T.i.X.center) := by
  obtain ⟨O, h1, h2⟩ := S.M.relOpen.relOpen
  have hq : S.M.W = O := h2.trans (inter_eq_left.2 fun p _ m => isEmptyElim m)
  have hW : S.M.W ∈ 𝓝 (kcen S.T.i.X S.𝒜 S.h) := by
    rw [hq]; exact h1.mem_nhds (hq ▸ S.M_cen ▸ S.M.cen_mem)
  have hc : ContinuousOn S.M.g S.M.W := (S.M.smooth_g 1).isSc0.continuousOn_base
  have h3 : ∀ p, S.M.g p = S.pt p := fun p => congrFun S.M_g p
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h4 : Tendsto S.M.g (𝓝 (kcen S.T.i.X S.𝒜 S.h)) (𝓝 (S.M.g (kcen S.T.i.X S.𝒜 S.h))) := (hc _ (mem_of_mem_nhds hW)).continuousAt hW
    have h5 : S.M.g (kcen S.T.i.X S.𝒜 S.h) = S.T.i.X.center := (h3 _).trans (by rw [pt, inclK_kcen S.C]; exact S.C.fwd_cen)
    rw [h5] at h4
    exact h4.congr h3
  · filter_upwards [hW] with p hp
    have h6 := S.M.maps_g hp
    rw [h3 p] at h6; exact (S.T.mem_chart_O.1 h6).choose

/-- **Transversality near the centre.** -/
theorem eventually_transversal : ∀ᶠ p in 𝓝 (kcen S.T.i.X S.𝒜 S.h), ∃ hp : S.pt p ∈ S.T.i.X.O,
    PointCon.IsTransversal (W := S.T.i.X.ptEnds (S.pt p).2) (𝓁 := S.T.i.X.floorLevAt (S.pt p).2) (emC S.T.i.X.L) (aAt hp) (uAt hp) (pointConAt hp S.𝒜) := by
  filter_upwards [S.tendsto_pt.eventually self_mem_nhdsWithin, (S.tendsto_pt.mono_right nhdsWithin_le_nhds).eventually (eventually_transversal_at S.𝒜 S.h)] with p hp h1 using ⟨hp, h1 hp⟩

/-- **The orientation of the values of the constraints is constant near the centre.** -/
theorem eventually_conOr : ∃ ν, ∀ᶠ p in 𝓝 (kcen S.T.i.X S.𝒜 S.h), ∀ (hp : S.pt p ∈ S.T.i.X.O)
    (ht : PointCon.IsTransversal (W := S.T.i.X.ptEnds (S.pt p).2) (𝓁 := S.T.i.X.floorLevAt (S.pt p).2) (emC S.T.i.X.L) (aAt hp) (uAt hp) (pointConAt hp S.𝒜)), (pointConAt hp S.𝒜).conOr ht = ν :=
  ⟨_, (S.tendsto_pt.mono_right nhdsWithin_le_nhds).eventually (eventually_conOr_at S.𝒜 S.h)⟩

/-- **The variations at the points near the centre**, with the same complex orientation. -/
theorem eventually_var : ∃ κ : Or (Orientation.zK S.T.i.X.𝓕.DefPar), ∀ᶠ p in 𝓝 (kcen S.T.i.X S.𝒜 S.h), ∃ hs : SmoothJ S.T.i.X.strJ (S.pt p).2,
    ∃ 𝒱 : DomainVar (S.T.i.X.strJ (S.pt p).2) {x : S.T.i.X.Srf.S | x.2 ∈ (markedPieces S.T.i.X.B S.T.i.X.P x.1).Z} S.T.i.X.𝓕.DefPar, (∀ e, 𝒱.A e = KSfield S.T.i.X.strJ hs e) ∧ vcx 𝒱.rot_rot = κ := by
  refine ⟨vcx (varAt S.T.i.X.center_mem).rot_rot, ?_⟩
  filter_upwards [S.tendsto_pt.eventually self_mem_nhdsWithin] with p hp
  exact ⟨smoothJ_strJ hp, varAt hp, varAt_eq hp _, vcx_varAt hp _⟩

end CentreSetup
end SFT
