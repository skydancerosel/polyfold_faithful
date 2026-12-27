import SFT.Perturbation.ProductPositionCylVarCut

/-!
# Variations of a building which are supported on a trivial cylinder

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1 and 9.3, §18.3.

Let `X` be a chart at a building, and let `U` be the component of `x₀` in the domain, a trivial cylinder.

* `cutDef`: the part of the deformation parameters which belongs to `U`: the structure `j(v)` on `U`, and the structure of the centre off `U`. The restriction to the parts which are disjoint from `U` is `0`.
* `ChartData.cutP q`: the parameter with the map and the deformation of `q` on `U`, and those of the centre off `U`.
* **`ChartData.eventually_cutP_mem`**: if `q ∈ X.O` is near the centre and `r(q) = 0`, then `cutP q ∈ X.O`.
* **`PreChart.Part.varb_cutP`**: the variation `cutP q` does not change the parts without trivial cylinders.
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

/-! ## 1. The deformation parameters -/

section Def

variable {L : Type} {β : MarkedSurface L} {𝔡 : GoodDeformation β} (e : 𝔡.E ≃ₗ[ℂ] β.H1)

/-- The part of the parameters which belongs to the component `C`. -/
def cutE (C : ConnectedComponents β.X.S) : 𝔡.E →L[ℂ] 𝔡.E := LinearMap.toContinuousLinearMap (e.symm.toLinearMap.comp ((cutH β.Z C).comp e.toLinearMap))

theorem apply_cutE (C : ConnectedComponents β.X.S) (v : 𝔡.E) : e (cutE e C v) = cutH β.Z C (e v) := e.apply_symm_apply _

variable {e}

/-- The structures of `cutE v`. -/
theorem cutE_J (he : ∀ v ∈ 𝔡.V, Good (natT e) v ∧ 𝔡.j v = famJ (natT e) v) {C : ConnectedComponents β.X.S} {v : 𝔡.E} (hv : v ∈ 𝔡.V) (hv' : cutE e C v ∈ 𝔡.V) (y : β.X.S) :
    ((y : ConnectedComponents β.X.S) = C → (𝔡.j (cutE e C v)).J y = (𝔡.j v).J y) ∧ ((y : ConnectedComponents β.X.S) ≠ C → (𝔡.j (cutE e C v)).J y = β.X.j.J y) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 : (natT e (cutE e C v)).val y = (natT e v).val y := by
      ext1 w
      rw [natT_apply, natT_apply, Omega01.smul_apply, Omega01.smul_apply, apply_cutE, (natS_cutH _ _ y).1 h]
    rw [(he _ hv').2, (he _ hv).2, famJ_J (he _ hv').1, famJ_J (he _ hv).1, h1]
  · have h2 : (natT e (cutE e C v)).val y = 0 := by
      ext1 w
      rw [natT_apply, Omega01.smul_apply, apply_cutE, (natS_cutH _ _ y).2 h]; simp
    rw [(he _ hv').2]; exact famJ_eq_of_zero _ h2

/-- The restriction to a surface which does not meet `C`. -/
theorem pullH_cutH_of_disjoint {L' : Type} {β' : MarkedSurface L'} (f : HolEmb β'.X.j β.X.j) (hZ : MapsTo f.f β'.Z β.Z) {C : ConnectedComponents β.X.S} (hC : ∀ y, ((f.f y : β.X.S) : ConnectedComponents β.X.S) ≠ C) (a : β.H1) :
    f.pullH hZ (cutH β.Z C a) = 0 := by
  obtain ⟨A, rfl⟩ := Submodule.mkQ_surjective _ a
  have h1 : f.pullH hZ (cutH β.Z C (H1.mk _ _ A)) = H1.mk _ _ (f.pullΩ (cutΩ C A)) := rfl
  have h2 : f.pullΩ (cutΩ C A) = 0 := Omega01.ext fun y v => congrArg (fun T : E2 →L[ℝ] E2 => T v) (f.pullΩ_eq_zero (cutΩ_of_ne A (hC y)))
  refine h1.trans ?_
  rw [h2]; exact map_zero _

end Def

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

section Family

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {P F : Set (NodedSurface.sigma Y).S} {𝓕 : BuildingFamily B P F}

omit [Fintype I] in
theorem mem_component_iff [Finite I] {c : I} {x y : (Y c).S} : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ connectedComponent (⟨c, y⟩ : (NodedSurface.sigma Y).S) ↔ (x : ConnectedComponents (Y c).S) = (y : ConnectedComponents (Y c).S) := by
  have h1 : connectedComponent (⟨c, y⟩ : (NodedSurface.sigma Y).S) = Sigma.mk c '' connectedComponent y := connectedComponent_sigma (M := fun c => (Y c).S) c y
  refine (Set.ext_iff.1 h1 _).trans (Iff.trans ?_ ConnectedComponents.coe_eq_coe'.symm)
  constructor
  · rintro ⟨z, h3, h4⟩
    obtain rfl : z = x := sigma_mk_injective (β := fun c => (Y c).S) h4
    exact h3
  · exact fun h2 => ⟨x, h2, rfl⟩

omit [Fintype I] in
theorem component_fst [Finite I] {x x₀ : (NodedSurface.sigma Y).S} (h : x ∈ connectedComponent x₀) : x.1 = x₀.1 := by
  obtain ⟨c, y⟩ := x₀
  have h1 : connectedComponent (⟨c, y⟩ : (NodedSurface.sigma Y).S) = Sigma.mk c '' connectedComponent y := connectedComponent_sigma (M := fun c => (Y c).S) c y
  obtain ⟨z, -, rfl⟩ := (Set.ext_iff.1 h1 _).1 h
  rfl

/-- **The part of the deformation parameters which belongs to the component of `x₀`.** -/
def cutDef (q : ∀ c, (𝓕.S.G c).𝔡.E ≃ₗ[ℂ] (markedPieces B P c).H1) (x₀ : (NodedSurface.sigma Y).S) : 𝓕.DefPar →L[ℂ] 𝓕.DefPar :=
  letI := Classical.decEq I
  (ContinuousLinearMap.single ℂ (fun c => (𝓕.S.G c).𝔡.E) x₀.1).comp ((cutE (β := markedPieces B P x₀.1) (q x₀.1) (x₀.2 : ConnectedComponents (Y x₀.1).S)).comp (ContinuousLinearMap.proj x₀.1))

variable {q : ∀ c, (𝓕.S.G c).𝔡.E ≃ₗ[ℂ] (markedPieces B P c).H1} {x₀ : (NodedSurface.sigma Y).S}

theorem cutDef_same (v : 𝓕.DefPar) : cutDef q x₀ v x₀.1 = cutE (β := markedPieces B P x₀.1) (q x₀.1) (x₀.2 : ConnectedComponents (Y x₀.1).S) (v x₀.1) :=
  letI := Classical.decEq I
  Pi.single_eq_same (M := fun c => (𝓕.S.G c).𝔡.E) _ _

theorem cutDef_ne (v : 𝓕.DefPar) {c : I} (h : c ≠ x₀.1) : cutDef q x₀ v c = 0 :=
  letI := Classical.decEq I
  Pi.single_eq_of_ne (M := fun c => (𝓕.S.G c).𝔡.E) h _

/-- **The structures of `cutDef v`**: that of `v` on `U`, that of the centre off `U`. -/
theorem eventually_cutDef_J (hq : ∀ c, ∀ v ∈ (𝓕.S.G c).𝔡.V, Good (natT (q c)) v ∧ (𝓕.S.G c).𝔡.j v = famJ (natT (q c)) v) (x₀ : (NodedSurface.sigma Y).S) : ∀ᶠ v : 𝓕.DefPar in 𝓝 0, ∀ x : (NodedSurface.sigma Y).S,
    (x ∈ connectedComponent x₀ → ((𝓕.S.G x.1).𝔡.j (cutDef q x₀ v x.1)).J x.2 = ((𝓕.S.G x.1).𝔡.j (v x.1)).J x.2) ∧
      (x ∉ connectedComponent x₀ → ((𝓕.S.G x.1).𝔡.j (cutDef q x₀ v x.1)).J x.2 = ((𝓕.S.G x.1).𝔡.j 0).J x.2) := by
  have h1 : ∀ᶠ v : 𝓕.DefPar in 𝓝 0, v x₀.1 ∈ (𝓕.S.G x₀.1).𝔡.V := (continuous_apply x₀.1).continuousAt.eventually ((𝓕.S.G x₀.1).𝔡.isOpen_V.mem_nhds (𝓕.S.G x₀.1).𝔡.zero_mem)
  have h2 : ∀ᶠ v : 𝓕.DefPar in 𝓝 0, cutDef q x₀ v x₀.1 ∈ (𝓕.S.G x₀.1).𝔡.V := by
    refine ((continuous_apply x₀.1).comp (cutDef q x₀).continuous).continuousAt.eventually ((𝓕.S.G x₀.1).𝔡.isOpen_V.mem_nhds ?_)
    have h3 : cutDef q x₀ 0 x₀.1 = 0 := congrFun (map_zero (cutDef q x₀)) x₀.1
    change cutDef q x₀ 0 x₀.1 ∈ _
    rw [h3]; exact (𝓕.S.G x₀.1).𝔡.zero_mem
  filter_upwards [h1, h2] with v a1 a2 x
  by_cases hc : x.1 = x₀.1
  · obtain ⟨c, x⟩ := x
    obtain ⟨c₀, y⟩ := x₀
    obtain rfl : c = c₀ := hc
    have h3 : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ connectedComponent (⟨c, y⟩ : (NodedSurface.sigma Y).S) ↔ _ := mem_component_iff
    have h5 := cutDef_same (q := q) (x₀ := ⟨c, y⟩) v
    have h4 := cutE_J (β := markedPieces B P c) (e := q c) (hq c) (C := (y : ConnectedComponents (Y c).S)) a1 (Eq.mp (congrArg (· ∈ (𝓕.S.G c).𝔡.V) h5) a2) x
    have h6 : ((𝓕.S.G c).𝔡.j (cutDef q ⟨c, y⟩ v c)).J x = ((𝓕.S.G c).𝔡.j (cutE (β := markedPieces B P c) (q c) (y : ConnectedComponents (Y c).S) (v c))).J x := congrArg (fun w => ((𝓕.S.G c).𝔡.j w).J x) h5
    exact ⟨fun h => h6.trans (h4.1 (h3.1 h)), fun h => h6.trans ((h4.2 fun h' => h (h3.2 h')).trans (by rw [(𝓕.S.G c).𝔡.j_zero]))⟩
  · rw [cutDef_ne v hc]
    refine ⟨fun h => absurd (component_fst h) hc, fun _ => rfl⟩

/-- **The restriction to a part which does not meet `U`** is `0`. -/
theorem DefRestr.lam_cutDef {I' : Type} [Fintype I'] {Y' : I' → NodalSurface 0} {C : BuildingData H (NodedSurface.sigma Y')} {ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} {P' F' : Set (NodedSurface.sigma Y').S} {𝓕' : BuildingFamily C P' F'}
    {𝔭 : PieceEmbs ε} {lam : 𝓕.DefPar →L[ℂ] 𝓕'.DefPar} (h : DefRestr q 𝔭 lam) (hd : ∀ y, ε y ∉ connectedComponent x₀) (v : 𝓕.DefPar) : lam (cutDef q x₀ v) = 0 := by
  funext c'
  obtain ⟨hZ, q', h1⟩ := h.coh c'
  refine q'.injective ((h1 _).trans ?_)
  refine Eq.trans ?_ (map_zero q').symm
  by_cases hc : 𝔭.κ c' = x₀.1
  · obtain ⟨c₀, y₀⟩ := x₀
    obtain rfl : 𝔭.κ c' = c₀ := hc
    have h2 := cutDef_same (q := q) (x₀ := ⟨𝔭.κ c', y₀⟩) v
    refine (congrArg (fun w => (𝔭.f c').pullH hZ (q _ w)) h2).trans ?_
    refine (congrArg _ (apply_cutE _ _ _)).trans (pullH_cutH_of_disjoint (β := markedPieces B P (𝔭.κ c')) (β' := markedPieces C P' c') (𝔭.f c') hZ (fun y h3 => hd ⟨c', y⟩ ?_) _)
    have h4 : (⟨𝔭.κ c', (𝔭.f c').f y⟩ : (NodedSurface.sigma Y).S) ∈ connectedComponent (⟨𝔭.κ c', y₀⟩ : (NodedSurface.sigma Y).S) := mem_component_iff.2 h3
    exact Eq.mpr (congrArg (· ∈ connectedComponent (⟨𝔭.κ c', y₀⟩ : (NodedSurface.sigma Y).S)) (𝔭.spec c' y)) h4
  · exact (congrArg (fun w => (𝔭.f c').pullH hZ (q _ w)) (cutDef_ne v hc)).trans ((congrArg _ (map_zero (q _))).trans (map_zero _))

end Family

/-! ## 2. The parameters of the chart -/

namespace ChartData

variable [T2Space Q] {X : ChartData δ} {x₀ : (NodedSurface.sigma X.Y).S} (ht : X.B.IsTrivialCyl x₀) (hnat : ∀ c, IsNatural (X.𝓕.S.G c).𝔡)

/-- The variation of the map and of the deformation parameters on `U`. -/
def cutV (q : X.Sp 0) : X.Var 0 := ((0, indZ (δ := δ) (hB := X.hB) (isCut_cyl ht) X.N 0 (q.1.2.2 - X.v₀)), cutDef (fun c => (hnat c).choose) x₀ q.2)

/-- **The parameter with the map and the deformation of `q` on `U`**, and those of the centre off `U`, without gluing. -/
def cutP (q : X.Sp 0) : X.Sp 0 := ((0, 0, X.v₀ + indZ (δ := δ) (hB := X.hB) (isCut_cyl ht) X.N 0 (q.1.2.2 - X.v₀)), cutDef (fun c => (hnat c).choose) x₀ q.2)

theorem center_add_cutV (q : X.Sp 0) : X.center + X.ins 0 (cutV ht hnat q) = cutP ht hnat q :=
  Prod.ext (Prod.ext (add_zero _) (Prod.ext (add_zero _) rfl)) (zero_add _)

theorem cutV_center : cutV ht hnat X.center = 0 := by
  refine Prod.ext (Prod.ext rfl ?_) (map_zero (cutDef (fun c => (hnat c).choose) x₀))
  change indZ (δ := δ) (hB := X.hB) (isCut_cyl ht) X.N 0 (X.v₀ - X.v₀) = 0
  rw [sub_self, map_zero]

/-- The map of `cutP q`. -/
theorem uOf_cutP (q : X.Sp 0) (x : (NodedSurface.sigma X.Y).S) : (x ∈ connectedComponent x₀ → mapOf δ X.𝓕.𝔅 X.L X.hB (cutP ht hnat q).1.2.2 x = mapOf δ X.𝓕.𝔅 X.L X.hB q.1.2.2 x) ∧
    (x ∉ connectedComponent x₀ → mapOf δ X.𝓕.𝔅 X.L X.hB (cutP ht hnat q).1.2.2 x = mapOf δ X.𝓕.𝔅 X.L X.hB X.v₀ x) := mapOf_cut (isCut_cyl ht) X.𝓕.𝔅 X.L X.v₀ q.1.2.2 x

/-- The linear part of `cutV`. -/
def cutVOp : ScOperator X.Sp X.Var :=
  SFT.pairOp (SFT.pairOp ((ScOperator.ofConst (0 : (FloorNode X.B → ℂ) →L[ℝ] (FloorNode X.B → ℂ))).comp
      ((ScBanach.prodFstOp (ScBanach.const (FloorNode X.B → ℂ)) (ZSp δ X.hB X.N)).comp ((ScBanach.prodSndOp (ScBanach.const (Fin X.B.top → ℝ)) ((ScBanach.const (FloorNode X.B → ℂ)).prod (ZSp δ X.hB X.N))).comp
        (ScBanach.prodFstOp (GSp δ X.hB X.N) (ScBanach.const X.𝓕.DefPar)))))
    ((indZ (δ := δ) (hB := X.hB) (isCut_cyl ht) X.N).comp ((ScBanach.prodSndOp (ScBanach.const (FloorNode X.B → ℂ)) (ZSp δ X.hB X.N)).comp ((ScBanach.prodSndOp (ScBanach.const (Fin X.B.top → ℝ)) ((ScBanach.const (FloorNode X.B → ℂ)).prod (ZSp δ X.hB X.N))).comp
        (ScBanach.prodFstOp (GSp δ X.hB X.N) (ScBanach.const X.𝓕.DefPar))))))
    ((ScOperator.ofConst ((cutDef (fun c => (hnat c).choose) x₀).restrictScalars ℝ)).comp (ScBanach.prodSndOp (GSp δ X.hB X.N) (ScBanach.const X.𝓕.DefPar)))

theorem cutV_eq (q : X.Sp 0) : cutV ht hnat q = cutVOp ht hnat 0 (q + -X.center) := by
  refine Prod.ext (Prod.ext rfl (congrArg (indZ (δ := δ) (hB := X.hB) (isCut_cyl ht) X.N 0) (sub_eq_add_neg q.1.2.2 X.v₀))) (congrArg (cutDef (fun c => (hnat c).choose) x₀) ?_)
  exact (by rw [neg_zero, add_zero] : q.2 = q.2 + -(0 : X.𝓕.DefPar))

/-- `q ↦ cutV q` is sc-smooth. -/
theorem isScSmooth_cutV (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) : IsScSmooth (E := X.Sp) (F := X.Var) univ (cutV ht hnat) :=
  (IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _) ((cutVOp ht hnat).isScSmooth (isScDomain_univ _)) (isScSmooth_add_const (X.Sp.smooth.neg_mem (X.center_smooth h)) (isScDomain_univ _)) (mapsTo_univ _ _)).congr (isScDomain_univ _)
    fun q _ => (cutV_eq ht hnat q).symm

include ht in
/-- Without gluing at the interfaces, `U` does not meet the discs of the glued pairs. -/
theorem offGlued_cyl {x : (GSp δ X.hB X.N) 0} (hx : x ∈ glueDom X.hB) (hr : ∀ m, x.1 m = 0) {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ connectedComponent x₀) : OffGlued X.𝓕.𝔅 x y := by
  rintro (z | e) h0 b hb
  · exact h0 ((glPar_iface x z).symm.trans ((glPar_iface_eq_zero_iff hx z).2 (hr _)))
  · have h1 := (mem_cylDisc_iff (isCut_cyl ht).clopen X.𝓕.𝔅 (pairPt_mem _) hb).1 hy
    cases b
    · exact nodeL_notMem e ((isCut_cyl ht).node _ h1 ⟨_, e.2.1, nodeL_mem e⟩)
    · exact nodeR_notMem e ((isCut_cyl ht).node _ h1 ⟨_, e.2.1, nodeR_mem e⟩)

include ht in
theorem anchor_notMem_cyl {i : Fin (X.B.top + 1)} {x : (NodedSurface.sigma X.Y).S} (hx : x ∈ X.A.Υ i) : x ∉ connectedComponent x₀ := fun h => (X.anchor_spec i x hx).1 (BuildingData.IsTrivialCyl.of_mem ht h)

/-- The levels of `cutP q` are those of the centre. -/
theorem level_cutP (q : X.Sp 0) : X.level (cutP ht hnat q) = X.lam := by
  funext j
  refine congrArg _ (Finset.sum_congr rfl fun y hy => ?_)
  rw [(uOf_cutP ht hnat q y).2 (anchor_notMem_cyl ht hy)]

theorem mem_glueDom_cutP (q : X.Sp 0) : (cutP ht hnat q).1 ∈ glueDom X.hB := mem_glueDom_zero (fun e => by rw [Pi.zero_apply, norm_zero]; norm_num) _

/-- The glued map of `cutP q`: nothing is glued. -/
theorem glueAt_cutP (q : X.Sp 0) {k : ∀ c, AlmostComplexStructure E2 (X.Y c).S} (hk : ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (k c)) {y : (NodedSurface.sigma X.Y).S} (hy : y ∉ X.B.punct) :
    glueAt X.β X.𝓕.𝔅 X.L hk (cutP ht hnat q).1 y = mapOf δ X.𝓕.𝔅 X.L X.hB (cutP ht hnat q).1.2.2 y :=
  glueAt_eq_mapOf (mem_glueDom_cutP ht hnat q) (fun _ => rfl) hk (fun j h0 => absurd ((pairGl_eq _ j).trans (BuildingFamily.glPar_zero _ _)) h0) hy

/-- **The parameters `cutP q` belong to the chart**, for `q ∈ X.O` near the centre with `r(q) = 0`. -/
theorem eventually_cutP_mem (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) : ∀ᶠ q in 𝓝 X.center, q ∈ X.O → (∀ m, q.1.1 m = 0) → cutV ht hnat q ∈ X.varDom ∧ cutP ht hnat q ∈ X.O ∧ X.var (cutV ht hnat q) = cutP ht hnat q := by
  have h1 : Tendsto (cutV ht hnat) (𝓝 X.center) (𝓝 0) := by
    have h2 := (isScSmooth_cutV ht hnat h).isSc1.isSc0.continuousOn_base.continuousAt (x := X.center) univ_mem
    rw [ContinuousAt, cutV_center] at h2; exact h2
  filter_upwards [h1.eventually (X.isOpen_varDom.mem_nhds X.zero_mem_varDom)] with q a1 hq hr
  have hU : cutP ht hnat q ∈ X.retr.U := center_add_cutV ht hnat q ▸ a1
  have hl := toLevel_eq (level_cutP ht hnat q)
  obtain ⟨k, hk⟩ : ∃ k : ∀ c, AlmostComplexStructure E2 (X.Y c).S, ∀ c, (X.𝓕.𝔅.𝒟 c).AgreesOn (k c) := ⟨_, X.𝓕.agrees_parO q⟩
  have hcm := X.center_mem
  have hs : X.K.Sat X.L X.hB (X.toLevel (cutP ht hnat q)).1.2.2 := by
    rw [hl]
    intro z hz
    have h6 : anchorLevel X.𝓕.𝔅 X.L X.hB X.A (cutP ht hnat q).1.2.2 = X.lam := level_cutP ht hnat q
    rw [h6]
    by_cases hzU : z ∈ connectedComponent x₀
    · have h5 := sat_of_mem hq z hz
      have h7 : anchorLevel X.𝓕.𝔅 X.L X.hB X.A q.1.2.2 = X.lam := level_eq hq
      rw [h7] at h5
      rw [(uOf_cutP ht hnat q z).1 hzU]; exact h5
    · rw [(uOf_cutP ht hnat q z).2 hzU]
      exact sat_of_mem hcm z hz
  have hv : ∀ y ∈ MultiDisks.dom X.𝓕.𝔅.𝒟 (gluePar (X.toLevel (cutP ht hnat q)).1), y ∉ X.B.punct → (glueAt X.β X.𝓕.𝔅 X.L hk (X.toLevel (cutP ht hnat q)).1 y).2 ∈ range X.L.emb := by
    rw [hl]
    intro y _ hy'
    rw [glueAt_cutP ht hnat q _ hy']
    by_cases hyU : y ∈ connectedComponent x₀
    · have h5 := offGlued_cyl ht (mem_glueDom hq) hr hyU
      have h6 := glueAt_mem_range hq hk (mem_dom_of_offGlued (mem_glueDom hq) h5) hy'
      rw [glueAt_eq_mapOf (mem_glueDom hq) hr _ h5 hy'] at h6
      rw [(uOf_cutP ht hnat q y).1 hyU]; exact h6
    · have h5 : OffGlued X.𝓕.𝔅 X.center.1 y := fun j h0 => absurd ((pairGl_eq _ j).trans (BuildingFamily.glPar_zero _ _)) h0
      have h6 := glueAt_mem_range hcm hk (mem_dom_of_offGlued (mem_glueDom hcm) h5) hy'
      rw [glueAt_eq_mapOf (mem_glueDom hcm) (fun _ => rfl) _ h5 hy'] at h6
      rw [(uOf_cutP ht hnat q y).2 hyU]; exact h6
  have h2 := (retr_eq_tau_toLevel hU hs hk hv).2
  rw [hl, tau_zero (fun _ => rfl) rfl] at h2
  have h3 : X.retr (cutP ht hnat q) = cutP ht hnat q := h2
  refine ⟨a1, h3 ▸ X.retr.apply_mem_retract hU, ?_⟩
  rw [var, center_add_cutV]; exact h3

end ChartData

/-! ## 3. The parts of the building -/

section Restr

variable {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {I' : Type} [Finite I'] {Y' : I' → NodalSurface 0} {C : BuildingData H (NodedSurface.sigma Y')}
  {ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} {U : Set (NodedSurface.sigma Y).S} (hB : B.IsBuilding 3 (δ.δ 0).δ)

/-- The restriction of the maps to a part which does not meet `U` does not change. -/
theorem resZ_add_indZ (hR : C.IsRestr B ε) (hC : C.IsBuilding 3 (δ.δ 0).δ) (hT : C.top = 0) (hU : IsCutSet B U) (hd : ∀ y, ε y ∉ U) {N : ℕ} (v w : (ZSp δ hB N) 0) :
    hR.resZ hC hB 0 (v + indZ (δ := δ) (hB := hB) hU N 0 w) = hR.resZ hC hB 0 v := by
  refine ZSp.ext ?_ ?_
  · rw [BuildingData.IsRestr.resZ, BuildingData.IsRestr.resZ, ZSp.par_mk, ZSp.par_mk, par_add, par_indZ]
    have := isEmpty_ifacePair hC hT
    refine Prod.ext (funext fun z => isEmptyElim z) (funext fun z => ?_)
    have h0 : (hR.pEnd (.inr (.inr z))).pt ∉ U := by rw [hR.pt_pEnd]; exact hd _
    have h1 := cst_indPar U (ZSp.par w) (hR.pEnd (.inr (.inr z)))
    have h2 := phase_indPar U (ZSp.par w) (hR.pEnd (.inr (.inr z)))
    rw [PEnd.indAt, if_neg h0] at h1 h2
    exact Prod.ext ((PEnd.cst_add' _ _ _).trans ((congrArg _ h1).trans (add_zero _))) ((PEnd.phase_add' _ _ _).trans ((congrArg _ h2).trans (add_zero _)))
  · rw [BuildingData.IsRestr.resZ, BuildingData.IsRestr.resZ, ZSp.rest_mk, ZSp.rest_mk, rest_add, map_add]
    refine (congrArg _ (EndSystem.ev_injective fun y => ?_)).trans (add_zero _)
    rw [hR.ev_compE, ev_indZ, indicator_of_notMem (hd y), map_zero]

end Restr

namespace PreChart.Part

variable [T2Space Q] {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L}
  {I' : Type} [Fintype I'] {Y' : I' → NodalSurface 0} {C : BuildingData H (NodedSurface.sigma Y')} {D : PreChart δ B hB L R} {hC : C.IsBuilding 3 (δ.δ 0).δ} {ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔮 : D.Part hC ε)
  {β : ℝ → ℝ} {hβ : IsCutoff β} (S : D.Dom hβ) (S' : 𝔮.D'.Dom hβ) {x₀ : (NodedSurface.sigma Y).S} (ht : B.IsTrivialCyl x₀)

/-- The restriction of `cutP q` to a part without trivial cylinders is the centre of the part. -/
theorem res_cutP (q : (D.chart S).Sp 0) : 𝔮.res ((D.chart S).cutP ht 𝔮.nat q) = (𝔮.D'.chart S').center := by
  rw [← 𝔮.res_center S S']
  have hd : ∀ y, ε y ∉ connectedComponent x₀ := fun y h => 𝔮.not_cyl y (BuildingData.IsTrivialCyl.of_mem ht h)
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) ?_
  · exact resZ_add_indZ hB 𝔮.hR hC 𝔮.top (isCut_cyl ht) hd _ _
  · exact (𝔮.defr.lam_cutDef hd _).trans (map_zero 𝔮.lam).symm

/-- **The variation `cutV q` does not change the parts without trivial cylinders.** -/
theorem varb_cutV {q : (D.chart S).Sp 0} (h : (D.chart S).var ((D.chart S).cutV ht 𝔮.nat q) = (D.chart S).cutP ht 𝔮.nat q) : 𝔮.varb S S' ((D.chart S).cutV ht 𝔮.nat q) = (𝔮.D'.chart S').center := by
  rw [varb, h, 𝔮.res_cutP S S' ht q]
  exact (𝔮.D'.chart S').retr.apply_eq_self_of_mem_retract (𝔮.D'.chart S').center_mem

end PreChart.Part

end SFT
