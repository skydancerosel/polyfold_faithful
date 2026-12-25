import SFT.Building.ConstraintDerivative
import SFT.Building.ParamAction

/-!
# Good data (9.2, 9.3)

* `BuildingFamily.trFun`, **`bijective_trFun_center`**: the transversality (2) of the map to the constraints, and that it holds at the centre.
* **`BuildingFamily.GoodAt`**: the conditions (1), (2), (T) at a parameter `p`, with the regularity of the germs `φ_{o,x}` and of `E` at `(p, Ξ)`. **`eventually_goodAt`**: they hold near the
  centre.
* **`BuildingFamily.GoodData`**: an open invariant neighbourhood `O` of the centre in a set `𝒪` of parameters, such that `GoodAt` holds on `O`. Condition (3) of 9.2 is not contained in it.
  The set `𝒪` is arbitrary; the local model 8.4 is to be put in.
* **`GoodData.shrink`**: the parameters may be made smaller.
* **`Building.exists_goodData`**: existence for every building over a closed manifold and every invariant `𝒪` which contains the centre.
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

namespace BuildingFamily

variable (𝓕 : BuildingFamily B P F₀) {A : Anchors B} {L : BaseLoops B N} {ℛ : RN N → RN N} (K : Constraints (E := E) 𝓕.𝔅 A L.emb ℛ)
  (β : ℝ → ℝ) (g : ∀ c, MovingGerm (𝓕.T.F c))

/-! ## 1. Transversality -/

/-- The equation of the constraint at `z ∈ Ξ`, with a fixed level, along the map of `p`, in the chart at `z`. -/
def trFun (z : K.pts) (q : (𝓕.PSp N hB) 0 × E2) : (K.type z.1).tgt :=
  (K.type z.1).eqn (mapOf δ 𝓕.𝔅 L hB q.1.1.2.2 ⟨z.1.1, (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).symm q.2⟩) 0

theorem mem_off (z : K.pts) (hB : B.IsBuilding 3 (δ.δ 0).δ) : z.1 ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts := fun h => h.elim (K.notMem_punct z.2 (K.self_mem z.2)) fun h =>
  𝓕.con_notMem_union K hB z (mem_union.2 ⟨⟨_, mem_nodalPts_sigma.1 h⟩, self_mem_cdisk _ zero_le_one⟩)

theorem contDiffAt_trFun {v₀ : (ZSp δ hB N) 0} (hs : ∀ z ∈ K.pts, (mapOf δ 𝓕.𝔅 L hB v₀ z).2 ∈ (K.type z).C.ψ.source) (z : K.pts) :
    ContDiffAt ℝ 1 (𝓕.trFun K (hB := hB) z) (𝓕.pZero N hB v₀, 𝓕.xiZero K z) := by
  have e1 : (⟨z.1.1, (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).symm (𝓕.xiZero K z)⟩ : (NodedSurface.sigma Y).S) = z.1 := congrArg (Sigma.mk z.1.1) (𝓕.conPt_zero K z)
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).symm (𝓕.xiZero K z) :=
    (contMDiffOn_chart_symm _ (mem_chart_target E2 _)).contMDiffAt ((chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).open_target.mem_nhds (mem_chart_target E2 _))
  have h2 : ContMDiffAt 𝓘(ℝ, (𝓕.PSp N hB) 0 × E2) 𝓘(ℝ, E2) ((0 : ℕ) + 1)
      (fun q : (𝓕.PSp N hB) 0 × E2 => (⟨z.1.1, (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).symm q.2⟩ : (NodedSurface.sigma Y).S)) (𝓕.pZero N hB v₀, 𝓕.xiZero K z) :=
    (contMDiff_sigmaMk' z.1.1).contMDiffAt.comp _ ((h1.comp (f := fun q : (𝓕.PSp N hB) 0 × E2 => q.2) (𝓕.pZero N hB v₀, 𝓕.xiZero K z) contDiff_snd.contDiffAt.contMDiffAt).of_le (by simp))
  have h3 : ContDiffAt ℝ ((0 : ℕ) + 1) (fun q : (𝓕.PSp N hB) 0 × E2 => q.1.1.2.2) (𝓕.pZero N hB v₀, 𝓕.xiZero K z) :=
    (contDiff_snd.comp (contDiff_snd.comp (contDiff_fst.comp contDiff_fst))).contDiffAt
  have h4 := contDiffAt_mapOf_comp hB 𝓕.𝔅 L 0 h3 h2 (by rw [e1]; exact 𝓕.mem_off K z hB)
  rw [Nat.cast_zero, zero_add] at h4
  refine (K.type z.1).contDiffAt_eqn_comp (by simp) h4 contDiffAt_const ?_
  exact (congrArg (fun y : (NodedSurface.sigma Y).S => (mapOf δ 𝓕.𝔅 L hB v₀ y).2) e1).symm ▸ hs z.1 z.2

/-- **At the centre the map is transversal to the constraints** (8.2). -/
theorem bijective_trFun_center {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀) (hK : ∀ z ∈ K.pts, ConstraintAt A hB (K.type z) z) (z : K.pts) :
    Bijective (fderiv ℝ (fun e => 𝓕.trFun K z (𝓕.pZero N hB v₀, e)) (𝓕.xiZero K z)) := by
  have h1 := 𝓕.contDiffAt_trFun K (𝓕.center_mem_source K h₀ hK) z
  have hd : DifferentiableAt ℝ (fun e => 𝓕.trFun K z (𝓕.pZero N hB v₀, e)) (𝓕.xiZero K z) :=
    DifferentiableAt.comp (𝓕.xiZero K z) (f := fun e : E2 => (𝓕.pZero N hB v₀, e)) (h1.differentiableAt one_ne_zero) (by fun_prop)
  have hD := (K.type z.1).tgt.subtypeL.hasFDerivAt.comp (𝓕.xiZero K z) hd.hasFDerivAt
  have hoff := 𝓕.mem_off K z hB
  have hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, RN (K.type z.1).d) (fun x => (K.type z.1).H.h (B.u x)) z.1 :=
    ((K.type z.1).H.smooth.contMDiffAt.mdifferentiableAt (by simp)).comp z.1 ((hB.contMDiffAt_u le_rfl (fun h => hoff (Or.inl h)) fun h => hoff (Or.inr h)).mdifferentiableAt one_ne_zero)
  have ha : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) B.a z.1 := (hB.contMDiffAt_a le_rfl (fun h => hoff (Or.inl h)) fun h => hoff (Or.inr h)).mdifferentiableAt one_ne_zero
  let T₁ : E2 →L[ℝ] RN (K.type z.1).d := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, RN (K.type z.1).d) (fun x => (K.type z.1).H.h (B.u x)) z.1
  have a1 : HasFDerivAt (fun e : E2 => (K.type z.1).H.h (B.u ⟨z.1.1, (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).symm e⟩)) T₁ (𝓕.xiZero K z) :=
    hasFDerivAt_chart (c := z.1.1) (x := z.1.2) hu
  -- the values near `z`
  have e1 : (⟨z.1.1, (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).symm (𝓕.xiZero K z)⟩ : (NodedSurface.sigma Y).S) = z.1 := congrArg (Sigma.mk z.1.1) (𝓕.conPt_zero K z)
  have hc : ContinuousAt (fun e : E2 => (⟨z.1.1, (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).symm e⟩ : (NodedSurface.sigma Y).S)) (𝓕.xiZero K z) :=
    ContinuousAt.comp (f := (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).symm) (contMDiff_sigmaMk' (k := ∞) z.1.1).continuous.continuousAt
      ((chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).continuousAt_symm (mem_chart_target E2 _))
  have hc' : Tendsto (fun e : E2 => (⟨z.1.1, (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).symm e⟩ : (NodedSurface.sigma Y).S)) (𝓝 (𝓕.xiZero K z)) (𝓝 z.1) := by
    rw [ContinuousAt, e1] at hc; exact hc
  have hsrc : ∀ᶠ y in 𝓝 z.1, y ∉ B.punct ∧ L.emb (B.u y) ∈ (K.type z.1).C.ψ.source := by
    have b1 : ContinuousAt (fun y => L.emb (B.u y)) z.1 := L.smooth.continuous.continuousAt.comp (hB.continuousAt fun h => hoff (Or.inl h)).2
    refine ((hB.eventually_nhds fun h => hoff (Or.inl h)).mono fun y h => h.1).and (b1.eventually ((K.type z.1).C.ψ.open_source.mem_nhds ?_))
    change L.emb (B.u z.1) ∈ _
    rw [← (hK z.1 z.2).center]; exact (K.type z.1).C.center
  have hval : ∀ᶠ e in 𝓝 (𝓕.xiZero K z), (𝓕.trFun K z (𝓕.pZero N hB v₀, e)).1 =
      ((K.type z.1).dev (B.a ⟨z.1.1, (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).symm e⟩) 0, (K.type z.1).H.h (B.u ⟨z.1.1, (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).symm e⟩)) := by
    filter_upwards [hc'.eventually hsrc] with e he
    refine ((K.type z.1).eqn_val _ _).trans ?_
    have b1 : mapOf δ 𝓕.𝔅 L hB v₀ ⟨z.1.1, (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).symm e⟩ = _ := h₀.1 _ he.1
    refine Prod.ext (congrArg (fun w : ℝ × RN N => (K.type z.1).dev w.1 0) b1) ?_
    exact (congrArg (fun w : ℝ × RN N => (K.type z.1).C.pr ((K.type z.1).C.ψ w.2)) b1).trans ((K.type z.1).C.pr_emb _ he.2).2
  have hinj : Injective (fderiv ℝ (fun e => 𝓕.trFun K z (𝓕.pZero N hB v₀, e)) (𝓕.xiZero K z)) := by
    refine (injective_iff_map_eq_zero _).2 fun h hh => ?_
    let D : E2 →L[ℝ] ℝ × RN (K.type z.1).d := (K.type z.1).tgt.subtypeL.comp (fderiv ℝ (fun e => 𝓕.trFun K z (𝓕.pZero N hB v₀, e)) (𝓕.xiZero K z))
    have hDh : D h = 0 := (congrArg (K.type z.1).tgt.subtypeL hh).trans (map_zero _)
    have k1 : HasFDerivAt (fun e : E2 => (K.type z.1).H.h (B.u ⟨z.1.1, (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).symm e⟩))
        ((ContinuousLinearMap.snd ℝ ℝ (RN (K.type z.1).d)).comp D) (𝓕.xiZero K z) :=
      HasFDerivAt.congr_of_eventuallyEq ((ContinuousLinearMap.snd ℝ ℝ (RN (K.type z.1).d)).hasFDerivAt.comp _ hD) (hval.mono fun e he => (congrArg Prod.snd he).symm)
    have k2 : T₁ = (ContinuousLinearMap.snd ℝ ℝ (RN (K.type z.1).d)).comp D := a1.unique k1
    have k3 : T₁ h = 0 :=
      (congrArg (fun T : E2 →L[ℝ] RN (K.type z.1).d => T h) k2).trans (congrArg Prod.snd hDh)
    cases hz : (K.type z.1).lev with
    | none => exact ((hK z.1 z.2).first hz).2.1 (k3.trans (map_zero _).symm)
    | some r =>
      let T₂ : E2 →L[ℝ] ℝ × RN (K.type z.1).d := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × RN (K.type z.1).d) (fun x => (B.a x, (K.type z.1).H.h (B.u x))) z.1
      have a2 : HasFDerivAt (fun e : E2 => (B.a ⟨z.1.1, (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).symm e⟩, (K.type z.1).H.h (B.u ⟨z.1.1, (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).symm e⟩)))
        T₂ (𝓕.xiZero K z) := hasFDerivAt_chart (c := z.1.1) (x := z.1.2) (ha.prodMk_space hu)
      have k4 : HasFDerivAt (fun e : E2 => (B.a ⟨z.1.1, (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).symm e⟩, (K.type z.1).H.h (B.u ⟨z.1.1, (chartAt (H := E2) (M := (Y z.1.1).S) z.1.2).symm e⟩))) D (𝓕.xiZero K z) :=
        HasFDerivAt.congr_of_eventuallyEq (hD.add_const (r, 0)) (hval.mono fun e he => by
          refine Eq.trans ?_ (congrArg (· + ((r, 0) : ℝ × RN (K.type z.1).d)) he).symm
          refine Prod.ext ?_ (add_zero _).symm
          change _ = (K.type z.1).dev _ 0 + r
          rw [ConstraintType.dev, hz, Option.elim_some]; ring)
      have k5 : T₂ = D := a2.unique k4
      exact ((hK z.1 z.2).second r hz).2.2.1 (((congrArg (fun T : E2 →L[ℝ] ℝ × RN (K.type z.1).d => T h) k5).trans hDh).trans (map_zero _).symm)
  refine ⟨hinj, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (fderiv ℝ (fun e => 𝓕.trFun K z (𝓕.pZero N hB v₀, e)) (𝓕.xiZero K z)).toLinearMap)
    (finrank_euclideanSpace_fin.trans (K.type z.1).finrank_tgt.symm)).1 hinj

/-- The parameters of the surfaces depend continuously on `p` near the centre. -/
theorem tendsto_famPar (v₀ : (ZSp δ hB N) 0) (c : I) : Tendsto (fun p : (𝓕.PSp N hB) 0 => 𝓕.famPar p c) (𝓝 (𝓕.pZero N hB v₀)) (𝓝 0) := by
  have h1 : ContinuousAt (fun p : (𝓕.PSp N hB) 0 => 𝓕.famPar p c) (𝓕.pZero N hB v₀) := by
    refine ContinuousAt.prodMk (continuousAt_pi.2 fun e => ?_) (((continuous_apply c).comp continuous_snd).continuousAt)
    exact ContinuousAt.comp (g := fun x : (GSp δ hB N) 0 => glPar x (Sym2.map (Sigma.mk c) e.1)) (f := fun p : (𝓕.PSp N hB) 0 => p.1)
      (contDiffAt_glPar hB 0 (x := (𝓕.pZero N hB v₀).1) (mem_glueDom_zero (a := 0) (fun e => (norm_zero (E := ℂ)).trans_lt (by norm_num)) v₀).1 _).continuousAt continuous_fst.continuousAt
  exact 𝓕.famPar_zero v₀ c ▸ h1

theorem eventually_source {v₀ : (ZSp δ hB N) 0} (hs : ∀ z ∈ K.pts, (mapOf δ 𝓕.𝔅 L hB v₀ z).2 ∈ (K.type z).C.ψ.source) :
    ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), ∀ z ∈ K.pts, (mapOf δ 𝓕.𝔅 L hB p.1.2.2 z).2 ∈ (K.type z).C.ψ.source := (Finset.eventually_all _).2 fun z hz => by
  have h1 : ContinuousAt (fun p : (𝓕.PSp N hB) 0 => mapOf δ 𝓕.𝔅 L hB p.1.2.2 z) (𝓕.pZero N hB v₀) :=
    ContinuousAt.comp (f := fun p : (𝓕.PSp N hB) 0 => (p.1.2.2, z)) (g := fun q : (ZSp δ hB N) 0 × (NodedSurface.sigma Y).S => mapOf δ 𝓕.𝔅 L hB q.1 q.2)
      (contMDiffAt_mapOf hB 𝓕.𝔅 L 0 (v₀ := (𝓕.pZero N hB v₀).1.2.2) (𝓕.mem_off K ⟨z, hz⟩ hB)).continuousAt
      ((continuous_snd.comp (continuous_snd.comp continuous_fst)).prodMk continuous_const).continuousAt
  exact (continuousAt_snd.comp h1).eventually ((K.type z).C.ψ.open_source.mem_nhds (hs z hz))

/-! ## 2. The conditions on one parameter -/

/-- **The conditions of 9.2 at the parameter `p`**, without (3). -/
structure GoodAt (p : (𝓕.PSp N hB) 0) : Prop where
  glue : p.1 ∈ glueOpen hB
  /-- (1): `(ã(p), v)` lies in the parameter set of the family of surfaces -/
  param : ∀ c, 𝓕.famPar p c ∈ (𝓕.T.F c).O
  /-- the germs `φ_{o,x}` are smooth near `(ã(p), v, Ξ)` -/
  germ : ∀ c, ∀ᶠ t in 𝓝 ((𝓕.T.F c).toDomainPar ⟨_, param c⟩), IsSmoothGermAt .exponential (markLabel (markedPieces B P c)) (𝓕.T.F c) (g c).μ (g c).φ t
  /-- `φ_{o,Ξ} = Id` -/
  ident : ∀ c, (g c).μ ((𝓕.T.F c).toDomainPar ⟨_, param c⟩) = ⟨_, param c⟩ ∧
    ∀ y ∈ (𝓕.T.F c).𝒟.dom ((𝓕.T.F c).c .exponential ⟨_, param c⟩), (g c).φ ((𝓕.T.F c).toDomainPar ⟨_, param c⟩) ((𝓕.T.F c).𝒟.proj ((𝓕.T.F c).c .exponential ⟨_, param c⟩) y) =
      (𝓕.T.F c).𝒟.proj ((𝓕.T.F c).c .exponential ((g c).μ ((𝓕.T.F c).toDomainPar ⟨_, param c⟩))) y
  ident_inv : 𝓕.IdentAt g p
  /-- the values at `Ξ` lie in the charts of the constraints -/
  source : ∀ z ∈ K.pts, (mapOf δ 𝓕.𝔅 L hB p.1.2.2 z).2 ∈ (K.type z).C.ψ.source
  /-- (2): the map is transversal to the constraints at `Ξ` -/
  transversal : ∀ z, Bijective (fderiv ℝ (fun e => 𝓕.trFun K z (p, e)) (𝓕.xiZero K z))
  /-- `E` is of class `C^{m+1}` at `(p, Ξ)` on level `m` -/
  regular : ∀ (m : ℕ) (q : (𝓕.PSp N hB) m), (𝓕.PSp N hB).toBase m q = p →
    ContDiffAt ℝ (m + 1) (fun q : (𝓕.PSp N hB) m × (K.pts → E2) => 𝓕.conFun K β g ((𝓕.PSp N hB).toBase m q.1, q.2)) (q, 𝓕.xiZero K)
  /-- (T): the operator `D_x E(p, Ξ)` is invertible -/
  invertible : Bijective (fderiv ℝ (fun ξ : K.pts → E2 => 𝓕.conFun K β g (p, ξ)) (𝓕.xiZero K))

/-- **The conditions hold for all `p` near the centre** (Lemma 9.3). -/
theorem eventually_goodAt [∀ c, Fintype (markedPieces B P c).marks] {β : ℝ → ℝ} (hβ : IsCutoff β) (hA : ∀ i, ∀ υ ∈ A.Υ i, υ.2 ∉ (𝓕.S.G υ.1).𝒟.union) (hsp : ∀ c, IsSplit (𝓕.S.G c).𝔡)
    (hK : ∀ z ∈ K.pts, ConstraintAt A hB (K.type z) z) (hΥ : ∀ i, ∀ υ ∈ A.Υ i, ¬ B.IsTrivialCyl υ) {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀) :
    ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), 𝓕.GoodAt K β g p := by
  have hs := 𝓕.center_mem_source K h₀ hK
  obtain ⟨Φ, hΦ⟩ := 𝓕.exists_anchorLift A g hA
  have hι : ContinuousAt (fun p : (𝓕.PSp N hB) 0 => (p, 𝓕.xiZero K)) (𝓕.pZero N hB v₀) := by fun_prop
  have h1 := hι.eventually (𝓕.eventually_isReg K hA hΦ hs)
  have h2 := hι.eventually (𝓕.eventually_contDiffAt_conFun K (g := g) hβ hA hs)
  have h3 := hι.eventually (𝓕.eventually_bijective_fderiv K (g := g) hβ hA hs (𝓕.bijective_fderiv_center K hβ hA hsp hK hΥ h₀))
  have h4 : ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), ∀ z, Bijective (fderiv ℝ (fun e => 𝓕.trFun K z (p, e)) (𝓕.xiZero K z)) := eventually_all.2 fun z => by
    have hι' : ContinuousAt (fun p : (𝓕.PSp N hB) 0 => (p, 𝓕.xiZero K z)) (𝓕.pZero N hB v₀) := by fun_prop
    exact hι'.eventually (eventually_bijective_partial (𝓕.contDiffAt_trFun K hs z) (𝓕.bijective_trFun_center K h₀ hK z))
  have h5 : ∀ c, ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), ∃ h : 𝓕.famPar p c ∈ (𝓕.T.F c).O,
      (∀ᶠ t in 𝓝 ((𝓕.T.F c).toDomainPar ⟨_, h⟩), IsSmoothGermAt .exponential (markLabel (markedPieces B P c)) (𝓕.T.F c) (g c).μ (g c).φ t) ∧
      (g c).μ ((𝓕.T.F c).toDomainPar ⟨_, h⟩) = ⟨_, h⟩ ∧
      ∀ y ∈ (𝓕.T.F c).𝒟.dom ((𝓕.T.F c).c .exponential ⟨_, h⟩), (g c).φ ((𝓕.T.F c).toDomainPar ⟨_, h⟩) ((𝓕.T.F c).𝒟.proj ((𝓕.T.F c).c .exponential ⟨_, h⟩) y) =
        (𝓕.T.F c).𝒟.proj ((𝓕.T.F c).c .exponential ((g c).μ ((𝓕.T.F c).toDomainPar ⟨_, h⟩))) y := fun c => by
    have hsc : ContinuousAt (𝓕.T.F c).toDomainPar (0 : (𝓕.T.F c).O) := ((𝓕.T.F c).smoothVia 0).continuousAt continuousAt_subtype_val
    have b1 := (hsc.eventually (g c).smooth.eventually_nhds).and (g c).ident
    rw [nhds_subtype_eq_comap, eventually_comap] at b1
    have b2 := 𝓕.tendsto_famPar (hB := hB) v₀ c
    filter_upwards [b2.eventually ((𝓕.T.F c).isOpen_O.mem_nhds (𝓕.T.F c).zero_mem), b2.eventually b1] with p a1 a2
    exact ⟨a1, a2 ⟨_, a1⟩ rfl⟩
  filter_upwards [h1, h2, h3, h4, eventually_all.2 h5, 𝓕.eventually_identAt g v₀,
    (𝓕.eventually_source K hs)] with p a1 a2 a3 a4 a5 a6 a7
  exact ⟨a1.glue, fun c => (a5 c).1, fun c => (a5 c).2.1, fun c => (a5 c).2.2, a6, a7, a4, a2, a3⟩

/-! ## 3. Good data -/

variable [T2Space Q] {v₀ : (ZSp δ hB N) 0} (h₀ : IsCenter 𝓕.𝔅 L v₀) (hP : ∀ f : Building.Iso (bld hB) (bld hB), f.φ.φ '' P = P)

/-- `S` is invariant under the automorphisms of the building. -/
def IsInvariant (S : Set ((𝓕.PSp N hB) 0)) : Prop := ∀ f, ∀ p ∈ S, 𝓕.smulP h₀ f (hP f) p ∈ S

/-- **Good data** (9.2, without condition (3)): an open invariant neighbourhood `O` of the centre `p₀` in a given set `𝒪` of parameters such that the conditions hold at all `p ∈ O`.
For `𝒪` one takes the local model. -/
structure GoodData (𝒪 : Set ((𝓕.PSp N hB) 0)) where
  O : Set ((𝓕.PSp N hB) 0)
  isOpen : ∃ U, IsOpen U ∧ O = 𝒪 ∩ U
  mem : 𝓕.pZero N hB v₀ ∈ O
  invariant : 𝓕.IsInvariant h₀ hP O
  good : ∀ p ∈ O, 𝓕.GoodAt K β g p

theorem GoodData.subset {𝒪 : Set ((𝓕.PSp N hB) 0)} (D : 𝓕.GoodData K β g h₀ hP 𝒪) : D.O ⊆ 𝒪 := by
  obtain ⟨U, -, h⟩ := D.isOpen
  rw [h]; exact inter_subset_left

/-- **Every neighbourhood of the centre contains an open invariant neighbourhood.** -/
theorem exists_invariant_nhds {W : Set ((𝓕.PSp N hB) 0)} (hW : W ∈ 𝓝 (𝓕.pZero N hB v₀)) :
    ∃ U ⊆ W, IsOpen U ∧ 𝓕.pZero N hB v₀ ∈ U ∧ 𝓕.IsInvariant h₀ hP U := by
  have := (bld hB).finite_aut le_rfl (fun o => ((δ.δ 0).pos o).le) (δ.δ 0).lt
  refine ⟨⋂ f, 𝓕.smulP h₀ f (hP f) ⁻¹' interior W, fun p hp => ?_, isOpen_iInter_of_finite fun f => isOpen_interior.preimage (𝓕.continuous_smulP h₀ f (hP f)),
    mem_iInter.2 fun f => ?_, fun f p hp => mem_iInter.2 fun f' => ?_⟩
  · have h1 := mem_iInter.1 hp (Building.Iso.refl _)
    rw [mem_preimage, smulP_refl] at h1
    exact interior_subset h1
  · rw [mem_preimage, smulP_center]; exact mem_interior_iff_mem_nhds.2 hW
  · rw [mem_preimage, ← 𝓕.smulP_trans h₀ f f' (hP f) (hP f') (hP _)]; exact mem_iInter.1 hp _

/-- **The parameters may be made smaller**: every neighbourhood `W` of the centre contains good data. -/
theorem GoodData.shrink {𝒪 : Set ((𝓕.PSp N hB) 0)} (D : 𝓕.GoodData K β g h₀ hP 𝒪) {W : Set ((𝓕.PSp N hB) 0)} (hW : W ∈ 𝓝 (𝓕.pZero N hB v₀)) :
    ∃ D' : 𝓕.GoodData K β g h₀ hP 𝒪, D'.O ⊆ D.O ∩ W := by
  obtain ⟨U, h1, h2, h3, h4⟩ := 𝓕.exists_invariant_nhds h₀ hP hW
  obtain ⟨V, h5, h6⟩ := D.isOpen
  exact ⟨⟨D.O ∩ U, ⟨V ∩ U, h5.inter h2, by rw [h6, inter_assoc]⟩, ⟨D.mem, h3⟩, fun f p hp => ⟨D.invariant f p hp.1, h4 f p hp.2⟩, fun p hp => D.good p hp.1⟩,
    inter_subset_inter_right _ h1⟩

/-- **Good data exist** in every invariant set `𝒪` which contains the centre, if the conditions hold near the centre. -/
theorem nonempty_goodData {𝒪 : Set ((𝓕.PSp N hB) 0)} (h𝒪 : 𝓕.pZero N hB v₀ ∈ 𝒪) (hinv : 𝓕.IsInvariant h₀ hP 𝒪) (h : ∀ᶠ p in 𝓝 (𝓕.pZero N hB v₀), 𝓕.GoodAt K β g p) :
    Nonempty (𝓕.GoodData K β g h₀ hP 𝒪) := by
  obtain ⟨U, h1, h2, h3, h4⟩ := 𝓕.exists_invariant_nhds h₀ hP h
  exact ⟨⟨𝒪 ∩ U, ⟨U, h2, rfl⟩, ⟨h𝒪, h3⟩, fun f p hp => ⟨hinv f p hp.1, h4 f p hp.2⟩, fun p hp => h1 hp.2⟩⟩

end BuildingFamily

/-! ## 4. Existence for every building -/

/-- The anchors lie off the discs at the nodal points. -/
theorem BuildingFamily.anchor_notMem_union {A : Anchors B} (𝓕 : BuildingFamily B P (⋃ i, A.Υ i)) (hB : B.IsBuilding 3 (δ.δ 0).δ) (h : ∀ i, ∀ x ∈ A.Υ i, x ∉ B.special) :
    ∀ i, ∀ υ ∈ A.Υ i, υ.2 ∉ (𝓕.S.G υ.1).𝒟.union := fun i υ hυ =>
  𝓕.notMem_union (fun _ hx => 𝓕.notMem_disc hx (Or.inl (mem_iUnion.2 ⟨i, hυ⟩)) (h i υ hυ)) hB

/-- **Good data exist for every building over a closed manifold** (9.2, 9.3). The building is written on a finite family of nodal surfaces, with base parametrizations, anchors `Υ`,
constraints `K`, a uniformizing family of the domain and a centre `v₀`; the discs at the punctures and nodal points lie in prescribed neighbourhoods `U z`, which may depend on the
building but not on the other data. The base parametrizations depend on the periodic orbit only. For every cut-off function `β`, all germs `φ_{o,x}` and every invariant set `𝒪` which contains the
centre, there are good data in `𝒪`. -/
theorem Building.exists_goodData [T2Space Q] [CompactSpace Q] (δ : WeightSequence J) (α : Building H 3 (δ.δ 0).δ) :
    ∃ (I : Type) (_ : Fintype I) (Y : I → NodalSurface 0) (e : (NodedSurface.sigma Y).Iso α.dom) (hB : (α.data.pull e).IsBuilding 3 (δ.δ 0).δ),
      ∀ U : (NodedSurface.sigma Y).S → Set (NodedSurface.sigma Y).S, (∀ z, U z ∈ 𝓝 z) → ∃ (N : ℕ)
      (L : BaseLoops (α.data.pull e) N) (ℛ : RN N → RN N) (O₁ : Set (RN N)) (A : Anchors (α.data.pull e)) (P : Finset (NodedSurface.sigma Y).S)
      (𝓕 : BuildingFamily (α.data.pull e) P (⋃ i, A.Υ i)) (K : Constraints (E := E) 𝓕.𝔅 A L.emb ℛ) (v₀ : (ZSp δ hB N) 0) (h₀ : IsCenter 𝓕.𝔅 L v₀)
      (hP : ∀ f : Building.Iso (bld hB) (bld hB), f.φ.φ '' (P : Set (NodedSurface.sigma Y).S) = P),
      (∀ z z', (α.data.pull e).orbit z = (α.data.pull e).orbit z' → ((α.data.pull e).orbit z).isSome → L.γ z = L.γ z') ∧
      (∀ z ∈ (α.data.pull e).punct ∪ (NodedSurface.sigma Y).nodalPts, (𝓕.𝔅.chart z).symm '' closedBall 0 1 ⊆ U z) ∧
      K.pts = P ∧ (ContDiff ℝ ∞ ℛ ∧ IsOpen O₁ ∧ range L.emb ⊆ O₁ ∧ (∀ q, ℛ (L.emb q) = L.emb q) ∧ ∀ y ∈ O₁, ℛ y ∈ range L.emb) ∧
      (∀ i, ∀ x ∈ A.Υ i, ¬ (α.data.pull e).IsTrivialCyl x ∧ x ∉ (α.data.pull e).special) ∧
      (∀ c, HasStableComponents (Y c) (piecePts ((α.data.pull e).special ∪ P) c)) ∧
      (∀ z ∈ P, z ∉ (α.data.pull e).special ∧ (∀ i, z ∉ A.Υ i) ∧ ConstraintAt A hB (K.type z) z ∧
        ((K.type z).lev = none → (α.data.pull e).u z ∉ (α.data.pull e).circles ∧ (α.data.pull e).u z ∉ (α.data.pull e).u '' (α.data.pull e).special)) ∧
      (∀ f : Building.Iso (bld hB) (bld hB), K.IsInv f.φ) ∧ v₀ ∈ K.dom L hB ∧ K.kap L hB v₀ = v₀ ∧
      ∀ (β : ℝ → ℝ) (_ : IsCutoff β) (g : ∀ c, MovingGerm (𝓕.T.F c)) (𝒪 : Set ((𝓕.PSp N hB) 0)), 𝓕.pZero N hB v₀ ∈ 𝒪 → 𝓕.IsInvariant h₀ hP 𝒪 →
        Nonempty (𝓕.GoodData K β g h₀ hP 𝒪) := by
  obtain ⟨I, hI, Y, e, hB, hall⟩ := α.exists_split_family δ
  let _ : Fintype I := Fintype.ofFinite I
  refine ⟨I, inferInstance, Y, e, hB, fun U hU => ?_⟩
  obtain ⟨N, L, ℛ, O₁, A, P, 𝓕, K, v₀, hsp, hL, hsm, h1, h2, h3, -, h₀, h5, h6, h7, h8, h9⟩ := hall U hU
  refine ⟨N, L, ℛ, O₁, A, P, 𝓕, K, v₀, h₀, fun f => (h7 f).2, hL, hsm, h1, h2, h3, h5, h6, fun f => (h7 f).1, h8, h9, fun β hβ g 𝒪 h𝒪 hinv => ?_⟩
  have hfin : ∀ c, Finite (markedPieces (α.data.pull e) (P : Set (NodedSurface.sigma Y).S) c).marks := fun c =>
    (admissible_markedPieces hB P.finite_toSet (disjoint_left.2 fun z hz => (h6 z hz).1) c).finite
  let _ : ∀ c, Fintype (markedPieces (α.data.pull e) (P : Set (NodedSurface.sigma Y).S) c).marks := fun c => Fintype.ofFinite _
  exact 𝓕.nonempty_goodData K β g h₀ _ h𝒪 hinv (𝓕.eventually_goodAt K g hβ (𝓕.anchor_notMem_union hB fun i x hx => (h3 i x hx).2) hsp
    (fun z hz => (h6 z (h1 ▸ hz)).2.2.1) (fun i υ hυ => (h3 i υ hυ).1) h₀)

end SFT
