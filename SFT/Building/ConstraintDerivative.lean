import SFT.Building.ConstraintFunction
import SFT.Building.GluedCylinder

/-!
# The constraint function: values at `Ξ`, regularity, derivative (9.3)

* **`conFun_eq_zero_iff`**: `E(p, Ξ) = 0` if and only if the map of `p` satisfies the constraints; `conFun_xiZero` gives the value.
* **`eventually_contDiffAt_conFun`**: `E` is of class `C^{m+1}` in `(p, x)` on level `m`, for all `m`, near the points over one neighbourhood of `(p₀, Ξ)` on level `0`.
* **`bijective_fderiv_center`**: `D_x E(p₀, Ξ)` is invertible, if the deformation of the complex structures is chosen component by component (`IsSplit`). Then `φ_{0,x}` is the
  identity on every component on which `x = Ξ`, so the average over the anchors does not change when only the points on the trivial cylinders move (`eventually_lift_eq`).
* **`eventually_bijective_fderiv`**: then `D_x E(p, x)` is invertible for all `(p, x)` near `(p₀, Ξ)`. Here nothing is assumed about the deformation.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Fintype I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S}

theorem ConstraintType.contDiffAt_eqn_comp {φ : Q → RN N} {ℛ : RN N → RN N} (D : ConstraintType (E := E) φ ℛ) {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {k : WithTop ℕ∞} (hk : k ≤ ∞) {w : Z → ℝ × RN N} {l : Z → ℝ} {q : Z} (hw : ContDiffAt ℝ k w q) (hl : ContDiffAt ℝ k l q) (h : (w q).2 ∈ D.C.ψ.source) :
    ContDiffAt ℝ k (fun q => D.eqn (w q) (l q)) q :=
  ContDiffAt.comp (g := fun q : (ℝ × RN N) × ℝ => D.eqn q.1 q.2) (f := fun q => (w q, l q)) q ((D.contDiffAt_eqn (q := (w q, l q)) h).of_le hk) (hw.prodMk hl)

theorem hasFDerivAt_chart_sigma {I : Type} {M : I → Type} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E2 (M i)] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : (Σ i, M i) → F} {c : I} {x : M c} (hk : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) k ⟨c, x⟩) :
    HasFDerivAt (fun e : E2 => k ⟨c, (chartAt (H := E2) x).symm e⟩) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, F) k ⟨c, x⟩ : E2 →L[ℝ] F) (chartAt (H := E2) x x) := by
  have h1 := hk.hasMFDerivAt.2
  rw [writtenInExtChartAt_sigma, extChartAt_sigma_apply, ModelWithCorners.range_eq_univ] at h1
  exact hasFDerivWithinAt_univ.1 h1

/-- **Invertible partial derivatives**: if `f` is of class `C¹` at `q₀` and `D_w f(q₀)` is bijective, then `D_w f(q)` is bijective for all `q` near `q₀`. -/
theorem eventually_bijective_partial {V W Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {f : V × W → Z} {q₀ : V × W} (h : ContDiffAt ℝ 1 f q₀)
    (hb : Bijective (fderiv ℝ (fun w => f (q₀.1, w)) q₀.2)) : ∀ᶠ q in 𝓝 q₀, Bijective (fderiv ℝ (fun w => f (q.1, w)) q.2) := by
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have h1 : ∀ᶠ q in 𝓝 q₀, ContDiffAt ℝ 1 f q := h.eventually (by simp)
  let R : (V × W →L[ℝ] Z) →L[ℝ] (W →L[ℝ] Z) := ContinuousLinearMap.precomp _ (ContinuousLinearMap.inr ℝ _ _)
  have h2 : ∀ q, ContDiffAt ℝ 1 f q → fderiv ℝ (fun w => f (q.1, w)) q.2 = R (fderiv ℝ f q) := fun q hq =>
    HasFDerivAt.fderiv (HasFDerivAt.comp q.2 (f := fun w => (q.1, w)) (hq.differentiableAt one_ne_zero).hasFDerivAt (hasFDerivAt_prodMk_right q.1 q.2))
  have h3 : ContinuousAt (fun q => R (fderiv ℝ f q)) q₀ := R.continuous.continuousAt.comp (h.fderiv_right (m := 0) (by simp)).continuousAt
  rw [h2 _ h] at hb
  let e := (LinearEquiv.ofBijective _ hb).toContinuousLinearEquiv
  have h4 : (e : W →L[ℝ] Z) = R (fderiv ℝ f q₀) := ContinuousLinearMap.ext fun _ => rfl
  filter_upwards [h1, h3.eventually (h4 ▸ ContinuousLinearEquiv.nhds e)] with q a1 a2
  obtain ⟨e', he'⟩ := a2
  rw [h2 q a1]
  exact he' ▸ e'.bijective

/-! ## 1. The values at `x = Ξ` -/

/-- `φ_{o,Ξ}⁻¹ = Id`. -/
theorem MovingGerm.eventually_inv_proj {L : Type} {α : MarkedSurface L} {F : LocalFamily α} (g : MovingGerm F) : ∀ᶠ o in 𝓝 (0 : F.O),
    ∀ p ∈ F.𝒟.dom (F.c .exponential o), g.inv (F.toDomainPar o) (F.𝒟.proj (F.c .exponential (g.μ (F.toDomainPar o))) p) = F.𝒟.proj (F.c .exponential o) p := by
  have hsc : ContinuousAt F.toDomainPar (0 : F.O) := (F.smoothVia 0).continuousAt continuousAt_subtype_val
  filter_upwards [g.ident, hsc.eventually g.inv_apply] with o h1 h2 p hp
  rw [← h1.2 p hp]; exact h2.1 _

namespace BuildingFamily

variable (𝓕 : BuildingFamily B P F₀) {A : Anchors B} {L : BaseLoops B N} {ℛ : RN N → RN N} (K : Constraints (E := E) 𝓕.𝔅 A L.emb ℛ)
  {β : ℝ → ℝ} {g : ∀ c, MovingGerm (𝓕.T.F c)}

/-- `φ_{o,Ξ}⁻¹ = Id` at the parameter `o`. -/
def IdentAt (g : ∀ c, MovingGerm (𝓕.T.F c)) (p : (𝓕.PSp N hB) 0) : Prop := ∀ c, ∃ h : 𝓕.famPar p c ∈ (𝓕.T.F c).O,
  ∀ y ∈ (𝓕.S.G c).𝒟.dom ((𝓕.T.F c).c .exponential ⟨_, h⟩), (g c).inv ((𝓕.T.F c).toDomainPar ⟨_, h⟩)
    ((𝓕.S.G c).𝒟.proj ((𝓕.T.F c).c .exponential ((g c).μ ((𝓕.T.F c).toDomainPar ⟨_, h⟩))) y) = (𝓕.S.G c).𝒟.proj ((𝓕.T.F c).c .exponential ⟨_, h⟩) y

/-- **`E(p, Ξ)`**: the equations of the constraints for `ũ(z)` and the averages `ℓ_i(ũ)`. -/
theorem conFun_xiZero (hβ : IsCutoff β) (hA : ∀ i, ∀ υ ∈ A.Υ i, υ.2 ∉ (𝓕.S.G υ.1).𝒟.union) {p : (𝓕.PSp N hB) 0} (hp : 𝓕.IdentAt g p) (z : K.pts) :
    𝓕.conFun K β g (p, 𝓕.xiZero K) z = (K.type z.1).eqn (mapOf δ 𝓕.𝔅 L hB p.1.2.2 z.1) (anchorLevel 𝓕.𝔅 L hB A p.1.2.2 (flo hB z.1)) := by
  have k1 : 𝓕.conVal K β (p, 𝓕.xiZero K) z.1.1 ((𝓕.S.G z.1.1).𝒟.proj _ (𝓕.conPt K (𝓕.xiZero K) z)) =
      tShift (gluedShift p.1.1 (flo hB z.1)) (mapOf δ 𝓕.𝔅 L hB p.1.2.2 z.1) := by
    rw [𝓕.conPt_zero K z]
    exact 𝓕.conVal_core K hβ _ (𝓕.con_notMem_union K hB z) (K.notMem_punct z.2 (K.self_mem z.2))
  have k2 : ∀ υ ∈ A.Υ (flo hB z.1), 𝓕.conVal K β (p, 𝓕.xiZero K) υ.1 ((g υ.1).inv (𝓕.conTau K (p, 𝓕.xiZero K) υ.1)
      ((𝓕.S.G υ.1).𝒟.proj ((𝓕.T.F υ.1).c .exponential ((g υ.1).μ (𝓕.conTau K (p, 𝓕.xiZero K) υ.1))) υ.2)) =
        tShift (gluedShift p.1.1 (flo hB z.1)) (mapOf δ 𝓕.𝔅 L hB p.1.2.2 υ) := fun υ hυ => by
    obtain ⟨h, h1⟩ := hp υ.1
    have e : 𝓕.conTau K (p, 𝓕.xiZero K) υ.1 = (𝓕.T.F υ.1).toDomainPar ⟨_, h⟩ :=
      congrArg₂ (movePar (𝓕.T.F υ.1)) (moveO_eq (𝓕.T.F υ.1) (w := 𝓕.moveW K (p, 𝓕.xiZero K) υ.1) h) ((congrArg (movePt _) (𝓕.moveXi_zero K υ.1)).trans (movePt_zero _))
    have key : ∀ τ, τ = (𝓕.T.F υ.1).toDomainPar ⟨_, h⟩ → (g υ.1).inv τ ((𝓕.S.G υ.1).𝒟.proj ((𝓕.T.F υ.1).c .exponential ((g υ.1).μ τ)) υ.2) =
        (𝓕.S.G υ.1).𝒟.proj (GluingProfile.exponential.par τ.1) υ.2 := by
      rintro τ rfl
      exact h1 υ.2 (mem_dom_of_not_mem fun x hx => hA _ υ hυ (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩))
    refine (congrArg (𝓕.conVal K β (p, 𝓕.xiZero K) υ.1) (key _ e)).trans ((𝓕.conVal_core K hβ _ (hA _ υ hυ) (A.off _ υ hυ)).trans ?_)
    rw [show flo hB z.1 = flo hB ⟨υ.1, υ.2⟩ from Fin.ext (A.floor _ υ hυ).symm]
    rfl
  have hc : ((A.Υ (flo hB z.1)).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 (A.nonempty _))
  have b3 : 𝓕.conMean K β g (p, 𝓕.xiZero K) (flo hB z.1) = anchorLevel 𝓕.𝔅 L hB A p.1.2.2 (flo hB z.1) + gluedShift p.1.1 (flo hB z.1) := by
    rw [conMean, Finset.sum_congr rfl fun υ hυ => congrArg Prod.fst (k2 υ hυ), anchorLevel]
    simp only [tShift]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add, inv_mul_cancel_left₀ hc]
  rw [conFun, k1, b3]
  exact (K.type z.1).eqn_shift _ _ _

/-- **`E(p, Ξ) = 0`** if the map satisfies the constraints. -/
theorem conFun_eq_zero_iff (hβ : IsCutoff β) (hA : ∀ i, ∀ υ ∈ A.Υ i, υ.2 ∉ (𝓕.S.G υ.1).𝒟.union) {p : (𝓕.PSp N hB) 0} (hp : 𝓕.IdentAt g p)
    (hs : ∀ z ∈ K.pts, (mapOf δ 𝓕.𝔅 L hB p.1.2.2 z).2 ∈ (K.type z).C.ψ.source) :
    𝓕.conFun K β g (p, 𝓕.xiZero K) = 0 ↔ ∀ z ∈ K.pts, (K.type z).Sat (mapOf δ 𝓕.𝔅 L hB p.1.2.2 z) (anchorLevel 𝓕.𝔅 L hB A p.1.2.2 (flo hB z)) := by
  rw [funext_iff, Subtype.forall]
  exact forall₂_congr fun z hz => by rw [𝓕.conFun_xiZero K hβ hA hp ⟨z, hz⟩, (K.type z).sat_iff_eqn (hs z hz)]; rfl

theorem eventually_identAt [∀ c, Fintype (markedPieces B P c).marks] (g : ∀ c, MovingGerm (𝓕.T.F c)) (v₀ : (ZSp δ hB N) 0) :
    ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), 𝓕.IdentAt g p := eventually_all.2 fun c => by
  have h1 : ContinuousAt (fun p : (𝓕.PSp N hB) 0 => 𝓕.famPar p c) (𝓕.pZero N hB v₀) := by
    refine ContinuousAt.prodMk (continuousAt_pi.2 fun e => ?_) (((continuous_apply c).comp continuous_snd).continuousAt)
    exact ContinuousAt.comp (g := fun x : (GSp δ hB N) 0 => glPar x (Sym2.map (Sigma.mk c) e.1)) (f := fun p : (𝓕.PSp N hB) 0 => p.1)
      (contDiffAt_glPar hB 0 (x := (𝓕.pZero N hB v₀).1) (mem_glueDom_zero (a := 0) (fun e => (norm_zero (E := ℂ)).trans_lt (by norm_num)) v₀).1 _).continuousAt continuous_fst.continuousAt
  have h2 : Tendsto (fun p : (𝓕.PSp N hB) 0 => 𝓕.famPar p c) (𝓝 (𝓕.pZero N hB v₀)) (𝓝 0) := 𝓕.famPar_zero v₀ c ▸ h1
  have h3 := (g c).eventually_inv_proj
  rw [nhds_subtype_eq_comap, eventually_comap] at h3
  filter_upwards [h2.eventually ((𝓕.T.F c).isOpen_O.mem_nhds (𝓕.T.F c).zero_mem), h2.eventually h3] with p a1 a2
  exact ⟨a1, a2 ⟨_, a1⟩ rfl⟩

/-! ## 2. Regularity on the levels -/

variable (Φ : ∀ υ : (NodedSurface.sigma Y).S, MoveSpace (𝓕.T.F υ.1) × (Y υ.1).S → (Y υ.1).S)

theorem contMDiff_sigmaMk' {k : WithTop ℕ∞} (c : I) : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) k (fun y : (Y c).S => (⟨c, y⟩ : (NodedSurface.sigma Y).S)) :=
  contMDiff_sigmaMk (M := fun c => (Y c).S) (J₀ := 𝓘(ℝ, E2)) c

/-- The conditions for the regularity of `conLoc`. -/
structure IsReg (q : (𝓕.PSp N hB) 0 × (K.pts → E2)) : Prop where
  glue : q.1.1 ∈ glueOpen hB
  tgt : ∀ z : K.pts, q.2 z ∈ (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).target
  off : ∀ z : K.pts, (⟨z.1.1, 𝓕.conPt K q.2 z⟩ : (NodedSurface.sigma Y).S) ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts
  src : ∀ z : K.pts, (mapOf δ 𝓕.𝔅 L hB q.1.1.2.2 ⟨z.1.1, 𝓕.conPt K q.2 z⟩).2 ∈ (K.type z.1).C.ψ.source
  lift : ∀ i, ∀ υ ∈ A.Υ i, ∀ [∀ c, Fintype (markedPieces B P c).marks],
    ContMDiffAt (𝓘(ℝ, MoveSpace (𝓕.T.F υ.1)).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (Φ υ) (𝓕.moveW K q υ.1, υ.2)
  offLift : ∀ i, ∀ υ ∈ A.Υ i, (⟨υ.1, Φ υ (𝓕.moveW K q υ.1, υ.2)⟩ : (NodedSurface.sigma Y).S) ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts

variable {Φ}

theorem contMDiffAt_conPt {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {q : Z × (K.pts → E2)} (z : K.pts) (hq : q.2 z ∈ (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).target) :
    ContMDiffAt 𝓘(ℝ, Z × (K.pts → E2)) 𝓘(ℝ, E2) ∞ (fun q : Z × (K.pts → E2) => 𝓕.conPt K q.2 z) q := by
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).symm (q.2 z) :=
    (contMDiffOn_chart_symm _ hq).contMDiffAt ((chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).open_target.mem_nhds hq)
  exact ContMDiffAt.comp (f := fun q : Z × (K.pts → E2) => q.2 z) q h1 ((contDiff_apply ℝ E2 z).comp contDiff_snd).contDiffAt.contMDiffAt

/-- **`E` is of class `C^{m+1}` on level `m`** at the points where the conditions hold. -/
theorem contDiffAt_conLoc [∀ c, Fintype (markedPieces B P c).marks] (m : ℕ) {q : (𝓕.PSp N hB) m × (K.pts → E2)} (hq : 𝓕.IsReg K Φ ((𝓕.PSp N hB).toBase m q.1, q.2)) :
    ContDiffAt ℝ (m + 1) (fun q : (𝓕.PSp N hB) m × (K.pts → E2) => 𝓕.conLoc K Φ ((𝓕.PSp N hB).toBase m q.1, q.2)) q := by
  have hle : ((m : WithTop ℕ∞) + 1) ≤ ∞ := by exact_mod_cast le_top
  obtain ⟨V, U, D, h⟩ := 𝓕.exists_psp_parts N hB m
  have hV : ContDiffAt ℝ (m + 1) (fun q : (𝓕.PSp N hB) m × (K.pts → E2) => V q.1) q := (V.contDiff.comp contDiff_fst).contDiffAt
  have e1 : ∀ (f : (𝓕.PSp N hB) m × (K.pts → E2) → (NodedSurface.sigma Y).S), ContDiffAt ℝ (m + 1) (fun q => mapOf δ 𝓕.𝔅 L hB ((ZSp δ hB N).toBase m (V q.1)) (f q)) q →
      ContDiffAt ℝ (m + 1) (fun q => mapOf δ 𝓕.𝔅 L hB ((𝓕.PSp N hB).toBase m q.1).1.2.2 (f q)) q := fun f hf => by
    have e : (fun q : (𝓕.PSp N hB) m × (K.pts → E2) => mapOf δ 𝓕.𝔅 L hB ((𝓕.PSp N hB).toBase m q.1).1.2.2 (f q)) =
      fun q => mapOf δ 𝓕.𝔅 L hB ((ZSp δ hB N).toBase m (V q.1)) (f q) := funext fun q => by rw [(h q.1).1]
    rw [e]; exact hf
  have a1 : ∀ z : K.pts, ContDiffAt ℝ (m + 1) (fun q : (𝓕.PSp N hB) m × (K.pts → E2) =>
      mapOf δ 𝓕.𝔅 L hB ((𝓕.PSp N hB).toBase m q.1).1.2.2 ⟨z.1.1, 𝓕.conPt K q.2 z⟩) q := fun z => by
    exact e1 _ (contDiffAt_mapOf_comp hB 𝓕.𝔅 L m hV (((contMDiff_sigmaMk' z.1.1).contMDiffAt).comp q ((𝓕.contMDiffAt_conPt K (q := q) z (hq.tgt z)).of_le hle)) (hq.off z))
  have a2 : ∀ i, ∀ υ ∈ A.Υ i, ContDiffAt ℝ (m + 1) (fun q : (𝓕.PSp N hB) m × (K.pts → E2) =>
      (mapOf δ 𝓕.𝔅 L hB ((𝓕.PSp N hB).toBase m q.1).1.2.2 ⟨υ.1, Φ υ (𝓕.moveW K ((𝓕.PSp N hB).toBase m q.1, q.2) υ.1, υ.2)⟩).1) q := fun i υ hυ => by
    refine contDiffAt_fst.comp q (e1 _ ?_)
    have b1 := ((𝓕.contDiffAt_moveW K m hq.glue υ.1).contMDiffAt).prodMk (contMDiffAt_const (I := 𝓘(ℝ, (𝓕.PSp N hB) m × (K.pts → E2))) (I' := 𝓘(ℝ, E2)) (c := υ.2))
    have b2 := ContMDiffAt.comp q (hq.lift i υ hυ) b1
    exact contDiffAt_mapOf_comp hB 𝓕.𝔅 L m hV (((contMDiff_sigmaMk' υ.1).contMDiffAt).comp q (b2.of_le hle)) (hq.offLift i υ hυ)
  refine contDiffAt_pi.2 fun z => ?_
  have a4 := ContDiffAt.sum fun υ hυ => a2 (flo hB z.1) υ hυ
  have a3 := (contDiffAt_const (𝕜 := ℝ) (n := (m + 1 : WithTop ℕ∞)) (c := ((A.Υ (flo hB z.1)).card : ℝ)⁻¹) (x := q)).mul a4
  exact (K.type z.1).contDiffAt_eqn_comp hle (a1 z) a3 (hq.src z)

theorem eventually_isReg [∀ c, Fintype (markedPieces B P c).marks] (hA : ∀ i, ∀ υ ∈ A.Υ i, υ.2 ∉ (𝓕.S.G υ.1).𝒟.union) (hΦ : 𝓕.IsAnchorLift (A := A) g Φ)
    {v₀ : (ZSp δ hB N) 0} (hs : ∀ z ∈ K.pts, (mapOf δ 𝓕.𝔅 L hB v₀ z).2 ∈ (K.type z).C.ψ.source) :
    ∀ᶠ q in 𝓝 (𝓕.pZero N hB v₀, 𝓕.xiZero K), 𝓕.IsReg K Φ q := by
  have hg : (𝓕.pZero N hB v₀).1 ∈ glueOpen hB := (mem_glueDom_zero (a := 0) (fun e => (norm_zero (E := ℂ)).trans_lt (by norm_num)) v₀).1
  have ho : IsOpen (B.punct ∪ (NodedSurface.sigma Y).nodalPts)ᶜ := ((hB.finite_punct).union (NodedSurface.sigma Y).finite_nodalPts).isClosed.isOpen_compl
  have hn : ∀ {υ : (NodedSurface.sigma Y).S}, υ.2 ∉ (𝓕.S.G υ.1).𝒟.union → υ ∉ B.punct → υ ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts := fun h1 h2 h =>
    h.elim h2 fun h => h1 (mem_union.2 ⟨⟨_, mem_nodalPts_sigma.1 h⟩, self_mem_cdisk _ zero_le_one⟩)
  have c1 : ∀ z : K.pts, ContinuousAt (fun q : (𝓕.PSp N hB) 0 × (K.pts → E2) => (⟨z.1.1, 𝓕.conPt K q.2 z⟩ : (NodedSurface.sigma Y).S)) (𝓕.pZero N hB v₀, 𝓕.xiZero K) := fun z =>
    ContinuousAt.comp (f := fun q : (𝓕.PSp N hB) 0 × (K.pts → E2) => 𝓕.conPt K q.2 z) (contMDiff_sigmaMk' (k := ∞) z.1.1).continuous.continuousAt (𝓕.continuousAt_conPt K v₀ z)
  have c1' : ∀ z : K.pts, (⟨z.1.1, 𝓕.conPt K (𝓕.xiZero K) z⟩ : (NodedSurface.sigma Y).S) = z.1 := fun z => congrArg (Sigma.mk z.1.1) (𝓕.conPt_zero K z)
  have hz : ∀ z : K.pts, z.1 ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts := fun z => hn (𝓕.con_notMem_union K hB z) (K.notMem_punct z.2 (K.self_mem z.2))
  have c2 : ∀ z : K.pts, ContinuousAt (fun q : (𝓕.PSp N hB) 0 × (K.pts → E2) => mapOf δ 𝓕.𝔅 L hB q.1.1.2.2 ⟨z.1.1, 𝓕.conPt K q.2 z⟩) (𝓕.pZero N hB v₀, 𝓕.xiZero K) := fun z =>
    ContinuousAt.comp (f := fun q : (𝓕.PSp N hB) 0 × (K.pts → E2) => (q.1.1.2.2, (⟨z.1.1, 𝓕.conPt K q.2 z⟩ : (NodedSurface.sigma Y).S)))
      (g := fun q : (ZSp δ hB N) 0 × (NodedSurface.sigma Y).S => mapOf δ 𝓕.𝔅 L hB q.1 q.2)
      (contMDiffAt_mapOf hB 𝓕.𝔅 L 0 (v₀ := (𝓕.pZero N hB v₀).1.2.2) (by rw [c1' z]; exact hz z)).continuousAt
      ((continuous_snd.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))).continuousAt.prodMk (c1 z))
  have d1 : ∀ υ : (NodedSurface.sigma Y).S, Tendsto (fun q : (𝓕.PSp N hB) 0 × (K.pts → E2) => (𝓕.moveW K q υ.1, υ.2)) (𝓝 (𝓕.pZero N hB v₀, 𝓕.xiZero K)) (𝓝 (moveZero (𝓕.T.F υ.1), υ.2)) := fun υ => by
    have h1 : ContinuousAt (fun q : (𝓕.PSp N hB) 0 × (K.pts → E2) => (𝓕.moveW K q υ.1, υ.2)) (𝓕.pZero N hB v₀, 𝓕.xiZero K) := (𝓕.continuousAt_moveW K v₀ υ.1).prodMk continuousAt_const
    have h0 : (𝓕.moveW K (𝓕.pZero N hB v₀, 𝓕.xiZero K) υ.1, υ.2) = (moveZero (𝓕.T.F υ.1), υ.2) := by rw [𝓕.moveW_zero K v₀]
    exact h0 ▸ h1
  have e1 : ∀ᶠ q in 𝓝 (𝓕.pZero N hB v₀, 𝓕.xiZero K), q.1.1 ∈ glueOpen hB := (continuous_fst.comp continuous_fst).continuousAt.eventually ((isOpen_glueOpen hB).mem_nhds hg)
  have e2 : ∀ᶠ q in 𝓝 (𝓕.pZero N hB v₀, 𝓕.xiZero K), ∀ z : K.pts, q.2 z ∈ (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).target := eventually_all.2 fun z =>
    ((continuous_apply z).comp continuous_snd).continuousAt.eventually ((chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).open_target.mem_nhds (mem_chart_target E2 _))
  have e3 : ∀ᶠ q in 𝓝 (𝓕.pZero N hB v₀, 𝓕.xiZero K), ∀ z : K.pts, (⟨z.1.1, 𝓕.conPt K q.2 z⟩ : (NodedSurface.sigma Y).S) ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts :=
    eventually_all.2 fun z => (c1 z).eventually (ho.mem_nhds fun h => hz z (c1' z ▸ h))
  have e4 : ∀ᶠ q in 𝓝 (𝓕.pZero N hB v₀, 𝓕.xiZero K), ∀ z : K.pts, (mapOf δ 𝓕.𝔅 L hB q.1.1.2.2 ⟨z.1.1, 𝓕.conPt K q.2 z⟩).2 ∈ (K.type z.1).C.ψ.source :=
    eventually_all.2 fun z => (continuousAt_snd.comp (c2 z)).eventually ((K.type z.1).C.ψ.open_source.mem_nhds (by
      change (mapOf δ 𝓕.𝔅 L hB v₀ ⟨z.1.1, 𝓕.conPt K (𝓕.xiZero K) z⟩).2 ∈ _
      rw [c1' z]; exact hs z.1 z.2))
  have e5 : ∀ᶠ q in 𝓝 (𝓕.pZero N hB v₀, 𝓕.xiZero K), ∀ i, ∀ υ ∈ A.Υ i,
      ContMDiffAt (𝓘(ℝ, MoveSpace (𝓕.T.F υ.1)).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (Φ υ) (𝓕.moveW K q υ.1, υ.2) :=
    eventually_all.2 fun i => (Finset.eventually_all _).2 fun υ hυ => (d1 υ).eventually (hΦ i υ hυ).1
  have e6 : ∀ᶠ q in 𝓝 (𝓕.pZero N hB v₀, 𝓕.xiZero K), ∀ i, ∀ υ ∈ A.Υ i, (⟨υ.1, Φ υ (𝓕.moveW K q υ.1, υ.2)⟩ : (NodedSurface.sigma Y).S) ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts :=
    eventually_all.2 fun i => (Finset.eventually_all _).2 fun υ hυ => by
      have h1 : ContinuousAt (fun y => (⟨υ.1, Φ υ y⟩ : (NodedSurface.sigma Y).S)) (moveZero (𝓕.T.F υ.1), υ.2) :=
        ContinuousAt.comp (f := Φ υ) (contMDiff_sigmaMk' (k := ∞) υ.1).continuous.continuousAt (hΦ i υ hυ).1.self_of_nhds.continuousAt
      refine (d1 υ).eventually (h1.eventually (ho.mem_nhds fun h => hn (hA i υ hυ) (A.off i υ hυ) ?_))
      have h2 : (⟨υ.1, Φ υ (moveZero (𝓕.T.F υ.1), υ.2)⟩ : (NodedSurface.sigma Y).S) = υ := congrArg (Sigma.mk υ.1) (hΦ i υ hυ).2.1
      exact h2 ▸ h
  filter_upwards [e1, e2, e3, e4, e5, e6] with q a1 a2 a3 a4 a5 a6
  exact ⟨a1, a2, a3, a4, fun i υ hυ {_} => by convert a5 i υ hυ, a6⟩

/-- **Near the centre the constraint function is of class `C^{m+1}` in `(p, x)` on level `m`**, for every `m`, with a neighbourhood on level `0` which does not depend on `m`. -/
theorem eventually_contDiffAt_conFun [∀ c, Fintype (markedPieces B P c).marks] (hβ : IsCutoff β) (hA : ∀ i, ∀ υ ∈ A.Υ i, υ.2 ∉ (𝓕.S.G υ.1).𝒟.union)
    {v₀ : (ZSp δ hB N) 0} (hs : ∀ z ∈ K.pts, (mapOf δ 𝓕.𝔅 L hB v₀ z).2 ∈ (K.type z).C.ψ.source) :
    ∀ᶠ q in 𝓝 (𝓕.pZero N hB v₀, 𝓕.xiZero K), ∀ (m : ℕ) (p : (𝓕.PSp N hB) m), (𝓕.PSp N hB).toBase m p = q.1 →
      ContDiffAt ℝ (m + 1) (fun q : (𝓕.PSp N hB) m × (K.pts → E2) => 𝓕.conFun K β g ((𝓕.PSp N hB).toBase m q.1, q.2)) (p, q.2) := by
  obtain ⟨Φ, hΦ⟩ := 𝓕.exists_anchorLift A g hA
  filter_upwards [𝓕.eventually_isReg K hA hΦ hs, (𝓕.eventually_conFun_eq K Φ hβ hA hΦ v₀).eventually_nhds] with q h1 h2 m p hp
  obtain ⟨p₁, ξ⟩ := q
  subst hp
  have h3 : ContinuousAt (fun q : (𝓕.PSp N hB) m × (K.pts → E2) => ((𝓕.PSp N hB).toBase m q.1, q.2)) (p, ξ) :=
    ((((𝓕.PSp N hB).toBase m).continuous.comp continuous_fst).prodMk continuous_snd).continuousAt
  exact (𝓕.contDiffAt_conLoc K m (q := (p, ξ)) h1).congr_of_eventuallyEq ((h3.eventually h2).mono fun q h => funext h)

/-! ## 3. The derivative at the centre -/

/-- The derivative in the coordinates of a chart of one piece is the derivative on the surface. -/
theorem hasFDerivAt_chart {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : (NodedSurface.sigma Y).S → F} {c : I} {x : (Y c).S}
    (hk : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) k ⟨c, x⟩) :
    HasFDerivAt (fun e : E2 => k ⟨c, (chartAt (H := E2) x).symm e⟩) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, F) k ⟨c, x⟩ : E2 →L[ℝ] F) (chartAt (H := E2) x x) := by
  exact hasFDerivAt_chart_sigma (M := fun c => (Y c).S) hk

/-- The value of the constraint function at the centre `p₀`. -/
theorem conLoc_center {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀) {ξ : K.pts → E2} (hr : 𝓕.IsReg K Φ (𝓕.pZero N hB v₀, ξ)) (z : K.pts) :
    (𝓕.conLoc K Φ (𝓕.pZero N hB v₀, ξ) z).1 = ((K.type z.1).dev (B.a ⟨z.1.1, 𝓕.conPt K ξ z⟩)
      (((A.Υ (flo hB z.1)).card : ℝ)⁻¹ * ∑ υ ∈ A.Υ (flo hB z.1), (mapOf δ 𝓕.𝔅 L hB v₀ ⟨υ.1, Φ υ (𝓕.moveW K (𝓕.pZero N hB v₀, ξ) υ.1, υ.2)⟩).1),
      (K.type z.1).H.h (B.u ⟨z.1.1, 𝓕.conPt K ξ z⟩)) := by
  have h1 : mapOf δ 𝓕.𝔅 L hB v₀ ⟨z.1.1, 𝓕.conPt K ξ z⟩ = _ := h₀.1 _ fun h => hr.off z (Or.inl h)
  have h2 : (mapOf δ 𝓕.𝔅 L hB v₀ ⟨z.1.1, 𝓕.conPt K ξ z⟩).2 ∈ (K.type z.1).C.ψ.source := hr.src z
  have h3 := (K.type z.1).C.pr_emb (B.u ⟨z.1.1, 𝓕.conPt K ξ z⟩) (by rw [h1] at h2; exact h2)
  refine ((K.type z.1).eqn_val _ _).trans (Prod.ext ?_ ?_)
  · exact congrArg (fun w : ℝ × RN N => (K.type z.1).dev w.1 _) h1
  · exact (congrArg (fun w : ℝ × RN N => (K.type z.1).C.pr ((K.type z.1).C.ψ w.2)) h1).trans h3.2

/-- **The points `φ_x⁻¹(υ)` do not move** if only the points on the trivial cylinders move. -/
theorem eventually_lift_eq [∀ c, Fintype (markedPieces B P c).marks] (hΦ : 𝓕.IsAnchorLift (A := A) g Φ) (hsp : ∀ c, IsSplit (𝓕.S.G c).𝔡)
    (hK : ∀ z ∈ K.pts, ConstraintAt A hB (K.type z) z) (hΥ : ∀ i, ∀ υ ∈ A.Υ i, ¬ B.IsTrivialCyl υ) {h : K.pts → E2} (hh : ∀ z : K.pts, (K.type z.1).lev = none → h z = 0)
    (v₀ : (ZSp δ hB N) 0) : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, ∀ υ ∈ A.Υ i, Φ υ (𝓕.moveW K (𝓕.pZero N hB v₀, 𝓕.xiZero K + t • h) υ.1, υ.2) = υ.2 := by
  refine eventually_all.2 fun i => (Finset.eventually_all _).2 fun υ hυ => ?_
  have h1 : ContinuousAt (fun t : ℝ => (𝓕.pZero N hB v₀, 𝓕.xiZero K + t • h)) 0 := by fun_prop
  have e0 : (𝓕.pZero N hB v₀, 𝓕.xiZero K + (0 : ℝ) • h) = (𝓕.pZero N hB v₀, 𝓕.xiZero K) := by rw [zero_smul, add_zero]
  have h2 : Tendsto (fun t : ℝ => 𝓕.moveW K (𝓕.pZero N hB v₀, 𝓕.xiZero K + t • h) υ.1) (𝓝 0) (𝓝 (moveZero (𝓕.T.F υ.1))) := by
    have h3 := 𝓕.continuousAt_moveW K v₀ υ.1
    rw [ContinuousAt, 𝓕.moveW_zero K v₀] at h3
    exact h3.comp (e0 ▸ h1)
  have h3 : Tendsto (fun t : ℝ => (𝓕.moveW K (𝓕.pZero N hB v₀, 𝓕.xiZero K + t • h) υ.1, υ.2)) (𝓝 0) (𝓝 (moveZero (𝓕.T.F υ.1), υ.2)) := h2.prodMk_nhds tendsto_const_nhds
  filter_upwards [h2.eventually ((g υ.1).inv_eq_on_component (𝓕.T.isUniformizing υ.1) (hsp υ.1) υ.2), h3.eventually (hΦ i υ hυ).2.2] with t a1 a2
  have b1 : (𝓕.moveW K (𝓕.pZero N hB v₀, 𝓕.xiZero K + t • h) υ.1).1 = 0 := 𝓕.famPar_zero v₀ υ.1
  have b2 := a1 b1 (fun j hj => ?_) υ.2 mem_connectedComponent
  · have b3 : (moveO (𝓕.T.F υ.1) (𝓕.moveW K (𝓕.pZero N hB v₀, 𝓕.xiZero K + t • h) υ.1)).1.1 = 0 := by
      rw [moveO_eq _ (by rw [b1]; exact (𝓕.T.F υ.1).zero_mem)]; exact congrArg Prod.fst b1
    exact MovingGerm.proj_injective_of_zero b3 (a2.2.trans b2)
  · change 𝓕.moveXi K _ υ.1 j = _
    unfold moveXi
    split_ifs with hz
    · have c1 : (⟨υ.1, j.1⟩ : (NodedSurface.sigma Y).S) ∈ connectedComponent υ :=
        (continuous_sigmaMk (σ := fun c => (Y c).S)).image_connectedComponent_subset υ.2 (mem_image_of_mem _ hj)
      have c2 : (K.type ⟨υ.1, j.1⟩).lev = none := by
        cases hl : (K.type ⟨υ.1, j.1⟩).lev with
        | none => rfl
        | some r => exact absurd (((hK _ hz).second r hl).1.of_mem (connectedComponent_eq c1 ▸ mem_connectedComponent)) (hΥ i υ hυ)
      have c3 : (𝓕.xiZero K + t • h) ⟨_, hz⟩ = 𝓕.xiZero K ⟨_, hz⟩ := by rw [Pi.add_apply, Pi.smul_apply, hh ⟨_, hz⟩ c2, smul_zero, add_zero]
      exact c3
    · rfl

/-- The centre satisfies the conditions for the charts of the constraints. -/
theorem center_mem_source {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀) (hK : ∀ z ∈ K.pts, ConstraintAt A hB (K.type z) z) :
    ∀ z ∈ K.pts, (mapOf δ 𝓕.𝔅 L hB v₀ z).2 ∈ (K.type z).C.ψ.source := fun z hz => by
  rw [h₀.1 z (K.notMem_punct hz (K.self_mem hz))]
  change L.emb (B.u z) ∈ _
  rw [← (hK z hz).center]; exact (K.type z).C.center

/-- **`D_x E(p₀, Ξ)` is injective.** -/
theorem injective_fderiv_center [∀ c, Fintype (markedPieces B P c).marks] (hβ : IsCutoff β) (hA : ∀ i, ∀ υ ∈ A.Υ i, υ.2 ∉ (𝓕.S.G υ.1).𝒟.union) (hsp : ∀ c, IsSplit (𝓕.S.G c).𝔡)
    (hK : ∀ z ∈ K.pts, ConstraintAt A hB (K.type z) z) (hΥ : ∀ i, ∀ υ ∈ A.Υ i, ¬ B.IsTrivialCyl υ) {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀) :
    Injective (fderiv ℝ (fun ξ : K.pts → E2 => 𝓕.conFun K β g (𝓕.pZero N hB v₀, ξ)) (𝓕.xiZero K)) := by
  obtain ⟨Φ, hΦ⟩ := 𝓕.exists_anchorLift A g hA
  have hι : ContinuousAt (fun ξ : K.pts → E2 => (𝓕.pZero N hB v₀, ξ)) (𝓕.xiZero K) := by fun_prop
  have r1 := 𝓕.eventually_isReg K hA hΦ (𝓕.center_mem_source K h₀ hK)
  rw [Filter.EventuallyEq.fderiv_eq (f := fun ξ : K.pts → E2 => 𝓕.conLoc K Φ (𝓕.pZero N hB v₀, ξ))
    ((hι.eventually (𝓕.eventually_conFun_eq K Φ hβ hA hΦ v₀)).mono fun ξ h => funext h)]
  have hd : DifferentiableAt ℝ (fun ξ : K.pts → E2 => 𝓕.conLoc K Φ (𝓕.pZero N hB v₀, ξ)) (𝓕.xiZero K) := by
    have a1 := (𝓕.contDiffAt_conLoc K 0 (q := (𝓕.pZero N hB v₀, 𝓕.xiZero K)) r1.self_of_nhds).differentiableAt (by simp)
    exact DifferentiableAt.comp (𝓕.xiZero K) (f := fun ξ : K.pts → E2 => (𝓕.pZero N hB v₀, ξ)) a1 (by fun_prop)
  refine (injective_iff_map_eq_zero _).2 fun h hh => ?_
  -- the curve `Ξ + t h`
  have c0 : 𝓕.xiZero K + (0 : ℝ) • h = 𝓕.xiZero K := by rw [zero_smul, add_zero]
  have hc : HasDerivAt (fun t : ℝ => 𝓕.xiZero K + t • h) h 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add (𝓕.xiZero K)
  have hG : HasDerivAt (fun t : ℝ => 𝓕.conLoc K Φ (𝓕.pZero N hB v₀, 𝓕.xiZero K + t • h)) 0 0 := by
    have a1 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => 𝓕.xiZero K + t • h) (0 : ℝ) (by rw [c0]; exact hd.hasFDerivAt) hc
    rw [hh] at a1; exact a1
  have hGz : ∀ z, HasDerivAt (fun t : ℝ => (𝓕.conLoc K Φ (𝓕.pZero N hB v₀, 𝓕.xiZero K + t • h) z).1) 0 0 := fun z =>
    ((K.type z.1).tgt.subtypeL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_pi.1 hG z)).congr_deriv (map_zero _)
  have hreg : ∀ᶠ t in 𝓝 (0 : ℝ), 𝓕.IsReg K Φ (𝓕.pZero N hB v₀, 𝓕.xiZero K + t • h) := by
    have a1 : ContinuousAt (fun t : ℝ => (𝓕.pZero N hB v₀, 𝓕.xiZero K + t • h)) 0 := by fun_prop
    have a2 : Tendsto (fun t : ℝ => (𝓕.pZero N hB v₀, 𝓕.xiZero K + t • h)) (𝓝 0) (𝓝 (𝓕.pZero N hB v₀, 𝓕.xiZero K)) := congrArg (Prod.mk (𝓕.pZero N hB v₀)) c0 ▸ a1
    exact a2.eventually r1
  have hzoff : ∀ z : K.pts, z.1 ∉ B.punct ∧ z.1 ∉ (NodedSurface.sigma Y).nodalPts := fun z =>
    ⟨K.notMem_punct z.2 (K.self_mem z.2), fun h => 𝓕.con_notMem_union K hB z (mem_union.2 ⟨⟨_, mem_nodalPts_sigma.1 h⟩, self_mem_cdisk _ zero_le_one⟩)⟩
  have hu : ∀ z : K.pts, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, RN (K.type z.1).d) (fun x => (K.type z.1).H.h (B.u x)) z.1 := fun z =>
    ((K.type z.1).H.smooth.contMDiffAt.mdifferentiableAt (by simp)).comp z.1 ((hB.contMDiffAt_u le_rfl (hzoff z).1 (hzoff z).2).mdifferentiableAt one_ne_zero)
  have hline : ∀ z : K.pts, HasDerivAt (fun t : ℝ => (𝓕.xiZero K + t • h) z) (h z) 0 := fun z => hasDerivAt_pi.1 hc z
  -- the points of the first kind
  have h1 : ∀ z : K.pts, (K.type z.1).lev = none → h z = 0 := fun z hz => by
    have a1 : HasFDerivAt (fun e : E2 => (K.type z.1).H.h (B.u ⟨z.1.1, (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).symm e⟩))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, RN (K.type z.1).d) (fun x => (K.type z.1).H.h (B.u x)) z.1 : E2 →L[ℝ] RN (K.type z.1).d) ((𝓕.xiZero K + (0 : ℝ) • h) z) := by
      rw [c0]; exact hasFDerivAt_chart (c := z.1.1) (x := z.1.2) (hu z)
    have a2 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (𝓕.xiZero K + t • h) z) (0 : ℝ) a1 (hline z)
    have a3 : HasDerivAt (fun t : ℝ => (𝓕.conLoc K Φ (𝓕.pZero N hB v₀, 𝓕.xiZero K + t • h) z).1.2) 0 0 := (hGz z).snd
    have a4 := HasDerivAt.congr_of_eventuallyEq a3 (f₁ := fun t : ℝ => (K.type z.1).H.h (B.u ⟨z.1.1, 𝓕.conPt K (𝓕.xiZero K + t • h) z⟩))
      (hreg.mono fun t ht => (congrArg Prod.snd (𝓕.conLoc_center K h₀ ht z)).symm)
    exact ((hK z.1 z.2).first hz).2.1 ((a2.unique a4).trans (map_zero _).symm)
  have h2 := 𝓕.eventually_lift_eq K hΦ hsp hK hΥ h1 v₀
  funext z
  cases hz : (K.type z.1).lev with
  | none => exact h1 z hz
  | some r =>
    have ha : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) B.a z.1 := (hB.contMDiffAt_a le_rfl (hzoff z).1 (hzoff z).2).mdifferentiableAt one_ne_zero
    have a1 : HasFDerivAt (fun e : E2 => (B.a ⟨z.1.1, (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).symm e⟩,
        (K.type z.1).H.h (B.u ⟨z.1.1, (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).symm e⟩)))
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN (K.type z.1).d) (fun x => (B.a x, (K.type z.1).H.h (B.u x))) z.1 : E2 →L[ℝ] ℝ × RN (K.type z.1).d) ((𝓕.xiZero K + (0 : ℝ) • h) z) := by
      rw [c0]; exact hasFDerivAt_chart (c := z.1.1) (x := z.1.2) (ha.prodMk_space (hu z))
    have a2 := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (𝓕.xiZero K + t • h) z) (0 : ℝ) a1 (hline z)
    let M : ℝ := ((A.Υ (flo hB z.1)).card : ℝ)⁻¹ * ∑ υ ∈ A.Υ (flo hB z.1), (mapOf δ 𝓕.𝔅 L hB v₀ υ).1
    have a3 : HasDerivAt (fun t : ℝ => (𝓕.conLoc K Φ (𝓕.pZero N hB v₀, 𝓕.xiZero K + t • h) z).1 + (M + r, 0)) 0 0 := (hGz z).add_const _
    have a4 := HasDerivAt.congr_of_eventuallyEq a3 (f₁ := fun t : ℝ => (B.a ⟨z.1.1, 𝓕.conPt K (𝓕.xiZero K + t • h) z⟩, (K.type z.1).H.h (B.u ⟨z.1.1, 𝓕.conPt K (𝓕.xiZero K + t • h) z⟩))) (by
      filter_upwards [hreg, h2] with t b1 b2
      rw [𝓕.conLoc_center K h₀ b1 z]
      have b3 : ((A.Υ (flo hB z.1)).card : ℝ)⁻¹ * ∑ υ ∈ A.Υ (flo hB z.1), (mapOf δ 𝓕.𝔅 L hB v₀ ⟨υ.1, Φ υ (𝓕.moveW K (𝓕.pZero N hB v₀, 𝓕.xiZero K + t • h) υ.1, υ.2)⟩).1 = M :=
        congrArg _ (Finset.sum_congr rfl fun υ hυ => congrArg (fun y => (mapOf δ 𝓕.𝔅 L hB v₀ ⟨υ.1, y⟩).1) (b2 _ υ hυ))
      rw [b3]
      refine Prod.ext ?_ (add_zero _).symm
      change _ = (K.type z.1).dev _ M + (M + r)
      rw [ConstraintType.dev, hz, Option.elim_some]; ring)
    exact ((hK z.1 z.2).second r hz).2.2.1 ((a2.unique a4).trans (map_zero _).symm)

/-- **`D_x E(p₀, Ξ)` is invertible** (Lemma 9.3). -/
theorem bijective_fderiv_center [∀ c, Fintype (markedPieces B P c).marks] (hβ : IsCutoff β) (hA : ∀ i, ∀ υ ∈ A.Υ i, υ.2 ∉ (𝓕.S.G υ.1).𝒟.union) (hsp : ∀ c, IsSplit (𝓕.S.G c).𝔡)
    (hK : ∀ z ∈ K.pts, ConstraintAt A hB (K.type z) z) (hΥ : ∀ i, ∀ υ ∈ A.Υ i, ¬ B.IsTrivialCyl υ) {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀) :
    Bijective (fderiv ℝ (fun ξ : K.pts → E2 => 𝓕.conFun K β g (𝓕.pZero N hB v₀, ξ)) (𝓕.xiZero K)) := by
  have h1 := 𝓕.injective_fderiv_center K (g := g) hβ hA hsp hK hΥ h₀
  refine ⟨h1, ?_⟩
  have h2 : Module.finrank ℝ (K.pts → E2) = Module.finrank ℝ (∀ z : K.pts, (K.type z.1).tgt) := by
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    exact Finset.sum_congr rfl fun z _ => finrank_euclideanSpace_fin.trans (K.type z.1).finrank_tgt.symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (fderiv ℝ (fun ξ : K.pts → E2 => 𝓕.conFun K β g (𝓕.pZero N hB v₀, ξ)) (𝓕.xiZero K)).toLinearMap) h2).1 h1

/-- **The derivative `D_x E(p, x)` is invertible for all `(p, x)` near `(p₀, Ξ)`**, if it is invertible at `(p₀, Ξ)`. -/
theorem eventually_bijective_fderiv [∀ c, Fintype (markedPieces B P c).marks] (hβ : IsCutoff β) (hA : ∀ i, ∀ υ ∈ A.Υ i, υ.2 ∉ (𝓕.S.G υ.1).𝒟.union)
    {v₀ : (ZSp δ hB N) 0} (hs : ∀ z ∈ K.pts, (mapOf δ 𝓕.𝔅 L hB v₀ z).2 ∈ (K.type z).C.ψ.source)
    (hb : Bijective (fderiv ℝ (fun ξ : K.pts → E2 => 𝓕.conFun K β g (𝓕.pZero N hB v₀, ξ)) (𝓕.xiZero K))) :
    ∀ᶠ q in 𝓝 (𝓕.pZero N hB v₀, 𝓕.xiZero K), Bijective (fderiv ℝ (fun ξ : K.pts → E2 => 𝓕.conFun K β g (q.1, ξ)) q.2) := by
  have h0 := (𝓕.eventually_contDiffAt_conFun K (g := g) hβ hA hs).self_of_nhds 0 (𝓕.pZero N hB v₀) rfl
  rw [Nat.cast_zero, zero_add] at h0
  exact eventually_bijective_partial h0 hb

end BuildingFamily

end SFT
