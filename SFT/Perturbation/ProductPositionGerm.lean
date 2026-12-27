import SFT.Perturbation.ProductPositionInsert
import SFT.Perturbation.ProductPositionSelf
import SFT.Perturbation.ProductPositionSystem

/-!
# The variations of a building and of its parts

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 8.4 and 9.3, §18.3.

Let `X` be a chart at a building `B` with the centre `p₀`.

* `ChartData.Var`: the parameters `(a, ũ, v)` without `r`; `ChartData.var u = X.retr (p₀ + (0, u))`: the variations of the centre with `r = 0`.
* `PreChart.Part.varb u`: the restriction of `var u` to a part with one floor, retracted into the chart of the part.
* **`PreChart.Part.scDeriv_varb_sigOp`**: the tangent vectors at the centres of the parts are independent of each other: for every tangent vector `τ` at the centre of the part, there is a direction `Σ τ` along which the derivative of `varb` is `τ` for this part, and `0` for the parts which are disjoint from it.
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

/-! ## 1. A right inverse of a derivative -/

section General

variable {V F G : ScBanach}

theorem relOpen_univ' {U : Set (V 0)} (hU : IsOpen U) : IsRelOpenInQuadrant V univ U := ⟨isPartialQuadrant_univ V, U, hU, by rw [inter_univ]⟩

theorem scDeriv_comp_apply' {C : Set (F 0)} {C' : Set (V 0)} {U : Set (F 0)} {U' : Set (V 0)} (hU : IsRelOpenInQuadrant F C U) (hU' : IsRelOpenInQuadrant V C' U') {f : F 0 → V 0} {g : V 0 → G 0} (hf : IsSc1 U f) (hg : IsSc1 U' g) (hfU : MapsTo f U U')
    {x : F 1} (hx : x ∈ F.lvlSet U 1) (h : F 0) : scDeriv U' g (levelMap f 1 x) (scDeriv U f x h) = scDeriv U (g ∘ f) x h := by
  obtain ⟨_, hchain⟩ := theorem_1_3_1 hU hU' hf hg hfU
  have := hchain (show ((x, h) : F.tangent 0) ∈ F.tangentSet U from hx)
  exact (congrArg Prod.snd this).symm

/-- The derivative of a constant map. -/
theorem scDeriv_const_apply {a : G 0} (ha : a ∈ G.smooth) (x : F 1) (h : F 0) : scDeriv (E := F) (F := G) univ (fun _ => a) x h = 0 := by
  have h0 := ((ScOperator.mk (E := F) (F := F) (fun _ => 0) fun _ _ => map_zero _).isScSmooth (isScDomain_univ F)).isSc1
  have h1 : IsScSmooth (E := F) (F := G) univ (fun _ => a) := isScSmooth_const_of_mem_smooth (isScDomain_univ _) ha
  have h2 := scDeriv_comp_apply' (relOpen_univ' isOpen_univ) (relOpen_univ' isOpen_univ) h0 h1.isSc1 (mapsTo_univ _ _) (mem_univ x) h
  rw [ScOperator.scDeriv_eq _ (isScDomain_univ _) (mem_univ _)] at h2
  exact h2.symm.trans (map_zero _)

/-- **A right inverse of a derivative.** Let `r` be a retraction with open domain, `c` a smooth point of its image, and `g(Σ(r(c + ξ) - c)) = k(r(c + ξ))` if `Σ(r(c + ξ) - c)` is in the domain of `g`, with an sc-operator `Σ` and an sc-smooth map `k`. Then `Dg(0) ∘ Σ = Dk(c)` on the tangent space at `c`. -/
theorem scDeriv_comp_section {U : Set (V 0)} (hU : IsOpen U) (h0 : (0 : V 0) ∈ U) {g : V 0 → G 0} (hg : IsScSmooth (E := V) (F := G) U g) {C : Set (F 0)} (r : ScRetraction F C) (hr : IsOpen r.U) {c : F 1} (hc : F.toBase 1 c ∈ r.retract) (hcs : F.toBase 1 c ∈ F.smooth)
    (T : ScOperator F V) {g' : F 0 → G 0} (hg' : IsScSmooth (E := F) (F := G) univ g') (h : ∀ ξ : F 0, F.toBase 1 c + ξ ∈ r.U → T 0 (r (F.toBase 1 c + ξ) - F.toBase 1 c) ∈ U → g (T 0 (r (F.toBase 1 c + ξ) - F.toBase 1 c)) = g' (r (F.toBase 1 c + ξ))) (ζ : F 0) :
    scDeriv U g 0 (T 0 (scDeriv r.U r c ζ)) = scDeriv univ g' c (scDeriv r.U r c ζ) := by
  set e := F.toBase 1 c with he
  have her : r e = e := r.apply_eq_self_of_mem_retract hc
  let W₁ : Set (F 0) := (fun ξ => ξ + e) ⁻¹' r.U
  have hW₁ : IsOpen W₁ := hr.preimage (continuous_add_const e)
  have hW₁d : IsScDomain F W₁ := (relOpen_univ' hW₁).isScDomain
  have h1 : IsScSmooth (E := F) (F := F) W₁ (fun ξ => r (ξ + e)) := r.isScSmooth.comp hW₁d r.isScDomain (isScSmooth_add_const hcs hW₁d) fun ξ hξ => hξ
  have h01 : (0 : F 0) ∈ W₁ := by
    change 0 + e ∈ r.U
    rw [zero_add]; exact r.retract_subset hc
  have h2 : IsScSmooth (E := F) (F := F) W₁ (fun ξ => r (ξ + e) + -e) := IsScSmooth.comp hW₁d (isScDomain_univ _) (isScSmooth_add_const (F.smooth.neg_mem hcs) (isScDomain_univ _)) h1 (mapsTo_univ _ _)
  have hk1 : r (0 + e) = e := by rw [zero_add, her]
  have hk0 : r (0 + e) + -e = 0 := by rw [hk1, add_neg_cancel]
  -- the domain of the composition
  let W : Set (F 0) := W₁ ∩ (fun ξ => T 0 (r (ξ + e) + -e)) ⁻¹' U
  have hcont : ContinuousOn (fun ξ => T 0 (r (ξ + e) + -e)) W₁ := (T 0).continuous.comp_continuousOn (IsSck.isSc0 (h2 0)).continuousOn_base
  have hW : IsOpen W := hcont.isOpen_inter_preimage hW₁ hU
  have hWd : IsScDomain F W := (relOpen_univ' hW).isScDomain
  have h0W : (0 : F 0) ∈ W := ⟨h01, by change T 0 (r (0 + e) + -e) ∈ U; rw [hk0, map_zero]; exact h0⟩
  have h0W₁ : (0 : F 1) ∈ F.lvlSet W 1 := by
    change F.toBase 1 0 ∈ W
    rw [map_zero]; exact h0W
  have hWW : W ⊆ W₁ := fun ξ hξ => hξ.1
  have b1 : IsScSmooth (E := F) (F := F) W (fun ξ => r (ξ + e)) := h1.of_subset hWd hWW
  have b2 : IsScSmooth (E := F) (F := F) W (fun ξ => r (ξ + e) + -e) := h2.of_subset hWd hWW
  have hTs := T.isScSmooth (isScDomain_univ F)
  have b3 : IsScSmooth (E := F) (F := V) W (fun ξ => T 0 (r (ξ + e) + -e)) := IsScSmooth.comp hWd (isScDomain_univ _) hTs b2 (mapsTo_univ _ _)
  have hlift0 : ∀ {A : ScBanach} (f : F 0 → A 0), f 0 = 0 → levelMap f 1 (0 : F 1) = 0 := fun f hf => levelMap_eq_of_toBase_eq (by rw [map_zero, map_zero, hf])
  -- the derivative of the inner map
  have d1 : ∀ ζ, scDeriv W (fun ξ => r (ξ + e)) 0 ζ = scDeriv r.U r c ζ := fun ζ => by
    have h5 := scDeriv_comp_apply' (relOpen_univ' hW) r.relOpen (isScSmooth_add_const hcs hWd).isSc1 r.isSc1 (fun v hv => hWW hv) h0W₁ ζ
    rw [GWMemoir.scDeriv_add_const_eq hWd hcs h0W₁, ContinuousLinearMap.id_apply, levelMap_eq_of_toBase_eq (y := c) (by rw [map_zero, zero_add])] at h5
    exact h5.symm
  have d2 : ∀ ζ, scDeriv W (fun ξ => r (ξ + e) + -e) 0 ζ = scDeriv r.U r c ζ := fun ζ => by
    have h5 := scDeriv_comp_apply' (relOpen_univ' hW) (relOpen_univ' isOpen_univ) b1.isSc1 (isScSmooth_add_const (F.smooth.neg_mem hcs) (isScDomain_univ _)).isSc1 (mapsTo_univ _ _) h0W₁ ζ
    rw [GWMemoir.scDeriv_add_const_eq (isScDomain_univ _) (F.smooth.neg_mem hcs) (mem_univ _), ContinuousLinearMap.id_apply, d1] at h5
    exact h5.symm
  have d3 : ∀ ζ, scDeriv W (fun ξ => T 0 (r (ξ + e) + -e)) 0 ζ = T 0 (scDeriv r.U r c ζ) := fun ζ => by
    have h5 := scDeriv_comp_apply' (g := T 0) (relOpen_univ' hW) (relOpen_univ' isOpen_univ) b2.isSc1 hTs.isSc1 (mapsTo_univ _ _) h0W₁ ζ
    rw [T.scDeriv_eq (isScDomain_univ _) (mem_univ _), d2] at h5
    exact h5.symm
  -- the two compositions
  have e1 := scDeriv_comp_apply' (g := g) (relOpen_univ' hW) (relOpen_univ' hU) b3.isSc1 hg.isSc1 (fun v hv => hv.2) h0W₁ ζ
  have e2 := scDeriv_comp_apply' (g := g') (relOpen_univ' hW) (relOpen_univ' isOpen_univ) b1.isSc1 hg'.isSc1 (mapsTo_univ _ _) h0W₁ ζ
  rw [hlift0 _ (by rw [hk0, map_zero]), d3] at e1
  rw [levelMap_eq_of_toBase_eq (y := c) (by rw [map_zero, hk1]), d1] at e2
  have h6 : IsScSmooth (E := F) (F := G) W (g ∘ fun ξ => T 0 (r (ξ + e) + -e)) := IsScSmooth.comp hWd (relOpen_univ' hU).isScDomain hg b3 fun v hv => hv.2
  have h7 : EqOn (g ∘ fun ξ => T 0 (r (ξ + e) + -e)) (g' ∘ fun ξ => r (ξ + e)) W := fun ξ hξ => by
    have h9 : ∀ w : F 0, w - e = w + -e := fun w => sub_eq_add_neg w e
    have h8 := h ξ (by rw [add_comm]; exact hξ.1)
    rw [add_comm e ξ, h9] at h8
    exact h8 hξ.2
  rw [e1, e2, Polyfold.scDeriv_congr hWd h6.isSc1 h7 h0W₁]

end General

open SmallDiskStructure BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [T2Space Q]

/-! ## 2. The variations with `r = 0` -/

namespace ChartData

variable (X : ChartData δ)

/-- **The variations** `((a, ũ), v)` of the centre with `r = 0`: the gluing parameters at the nodes, the map, and the deformation of the domain. -/
abbrev Var : ScBanach := ((ScBanach.const (FloorNode X.B → ℂ)).prod (ZSp δ X.hB X.N)).prod (ScBanach.const X.𝓕.DefPar)

/-- The variations as parameters with `r = 0`. -/
def ins : ScOperator X.Var X.Sp where
  lvl m := ((0 : ((ScBanach.const (FloorNode X.B → ℂ)).prod (ZSp δ X.hB X.N)) m →L[ℝ] (Fin X.B.top → ℝ)).prod (ContinuousLinearMap.id ℝ _)).prodMap (ContinuousLinearMap.id ℝ X.𝓕.DefPar)
  incl_comm _ _ := rfl

theorem ins_apply (u : X.Var 0) : X.ins 0 u = ((0, u.1), u.2) := rfl

/-- **The variation** `X.retr (p₀ + (0, u))`. -/
def var (u : X.Var 0) : X.Sp 0 := X.retr (X.center + X.ins 0 u)

theorem center_smooth (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) : X.center ∈ X.Sp.smooth := by
  refine ((X.Sp).mem_smooth_iff).2 fun m => ?_
  obtain ⟨y, hy⟩ := ((ZSp δ X.hB X.N).mem_smooth_iff).1 h m
  have h1 : ((ZSp δ X.hB X.N).toBase m y) = X.v₀ := hy
  refine ⟨((0, 0, y), 0), ?_⟩
  rw [ScBanach.prod_toBase, ScBanach.prod_toBase, ScBanach.prod_toBase, h1, map_zero, map_zero, map_zero]
  rfl

/-- The domain of the variations. -/
def varDom : Set (X.Var 0) := {u | X.center + X.ins 0 u ∈ X.retr.U}

theorem isOpen_varDom : IsOpen X.varDom := by
  obtain ⟨W, hW, h⟩ := X.retr.relOpen.2
  have h1 : X.varDom = (fun u => X.center + X.ins 0 u) ⁻¹' W := by
    ext u
    change X.center + X.ins 0 u ∈ X.retr.U ↔ _
    rw [h]
    exact ⟨fun h => h.1, fun h => ⟨h, fun m => le_of_eq (add_zero (0 : ℝ)).symm⟩⟩
  rw [h1]
  exact hW.preimage (continuous_const.add (X.ins 0).continuous)

theorem zero_mem_varDom : (0 : X.Var 0) ∈ X.varDom := by
  change X.center + X.ins 0 0 ∈ X.retr.U
  rw [map_zero, add_zero]
  exact X.retr.retract_subset X.center_mem

theorem var_zero : X.var 0 = X.center := by
  rw [var, map_zero, add_zero]
  exact X.retr.apply_eq_self_of_mem_retract X.center_mem

theorem isScSmooth_var (h : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) : IsScSmooth (E := X.Var) (F := X.Sp) X.varDom X.var := by
  have h0 := (relOpen_univ' X.isOpen_varDom).isScDomain
  have h1 : IsScSmooth (E := X.Var) (F := X.Sp) X.varDom (fun u => X.ins 0 u + X.center) :=
    IsScSmooth.comp h0 (isScDomain_univ _) (isScSmooth_add_const (X.center_smooth h) (isScDomain_univ _)) (X.ins.isScSmooth h0) (mapsTo_univ _ _)
  have h2 : MapsTo (fun u => X.ins 0 u + X.center) X.varDom X.retr.U := fun u hu => by
    have h3 := add_comm X.center (X.ins 0 u)
    exact (congrArg (fun p => p ∈ X.retr.U) h3).mp hu
  refine (IsScSmooth.comp h0 X.retr.isScDomain X.retr.isScSmooth h1 h2).congr h0 fun u _ => ?_
  exact congrArg X.retr (add_comm _ _)

theorem var_mem {u : X.Var 0} (hu : u ∈ X.varDom) : X.var u ∈ X.O := X.retr.apply_mem_retract hu

/-- The parameters `r` of a variation are `0`. -/
theorem var_r (u : X.Var 0) (m : Fin X.B.top) : (X.var u).1.1 m = 0 := by
  rw [var, X.retr_r]
  exact add_zero _

end ChartData

/-! ## 3. The variations of the parts -/

namespace PreChart.Part

variable {I I' : Type} [Fintype I] [Fintype I'] {Y : I → NodalSurface 0} {Y' : I' → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {C : BuildingData H (NodedSurface.sigma Y')} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L}
  {D : PreChart δ B hB L R} {hC : C.IsBuilding 3 (δ.δ 0).δ} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (𝔮 : D.Part hC e)
  {β : ℝ → ℝ} {hβ : IsCutoff β} (S : D.Dom hβ) (S' : 𝔮.D'.Dom hβ)

omit [T2Space Q] in
theorem _root_.SFT.isScSmooth_const_linear {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] (f : V →ₗ[ℝ] W) : IsScSmooth (E := ScBanach.const V) (F := ScBanach.const W) univ f :=
  (ScOperator.ofConst (LinearMap.toContinuousLinearMap f)).isScSmooth (isScDomain_univ _)

/-- The restriction of the parameters is sc-smooth. -/
theorem isScSmooth_res : IsScSmooth (E := D.𝓕.PSp N hB) (F := 𝔮.D'.𝓕.PSp N hC) univ 𝔮.res := by
  have h1 := isScSmooth_const_linear (LinearMap.funLeft ℝ ℝ fun m : Fin C.top => (⟨m + 𝔮.i, by have := 𝔮.htop; omega⟩ : Fin B.top))
  have h2 := isScSmooth_const_linear (LinearMap.funLeft ℝ ℂ 𝔮.agree.resNode)
  have h3 := isScSmooth_const_linear (𝔮.lam.restrictScalars ℝ).toLinearMap
  have a1 := IsScSmooth.prodMap (isScDomain_univ _) (isScDomain_univ _) (by rw [univ_prod_univ]; exact isScDomain_univ _) h2 (𝔮.hR.isScSmooth_resZ hC hB (N := N) 0)
  rw [univ_prod_univ] at a1
  have a2 := IsScSmooth.prodMap (isScDomain_univ _) (isScDomain_univ _) (by rw [univ_prod_univ]; exact isScDomain_univ _) h1 a1
  rw [univ_prod_univ] at a2
  have a3 := IsScSmooth.prodMap (isScDomain_univ _) (isScDomain_univ _) (by rw [univ_prod_univ]; exact isScDomain_univ _) a2 h3
  rw [univ_prod_univ] at a3
  exact a3

/-- **The variation of the part**: the restriction of the variation of the building, retracted into the chart of the part. -/
def varb (u : (D.chart S).Var 0) : (𝔮.D'.chart S').Sp 0 := (𝔮.D'.chart S').retr (𝔮.res ((D.chart S).var u))

/-- Its domain. -/
def varbDom : Set ((D.chart S).Var 0) := (D.chart S).varDom ∩ (fun u => 𝔮.res ((D.chart S).var u)) ⁻¹' (𝔮.D'.chart S').retr.U

theorem isOpen_retr_U : IsOpen (𝔮.D'.chart S').retr.U := by
  obtain ⟨W, hW, h⟩ := (𝔮.D'.chart S').retr.relOpen.2
  have hE : IsEmpty (Fin C.top) := by rw [𝔮.top]; infer_instance
  rw [h]
  have h1 : {p : (𝔮.D'.chart S').Sp 0 | ∀ m, 0 ≤ p.1.1 m} = univ := eq_univ_of_forall fun p m => hE.elim m
  rw [h1, inter_univ]
  exact hW

theorem continuousOn_res_var (h : D.v₀ ∈ (ZSp δ hB N).smooth) : ContinuousOn (fun u => 𝔮.res ((D.chart S).var u)) (D.chart S).varDom :=
  (IsScSmooth.comp (relOpen_univ' (D.chart S).isOpen_varDom).isScDomain (isScDomain_univ _) 𝔮.isScSmooth_res ((D.chart S).isScSmooth_var h) (mapsTo_univ _ _)).isSc1.isSc0.continuousOn_base

theorem isOpen_varbDom (h : D.v₀ ∈ (ZSp δ hB N).smooth) : IsOpen (𝔮.varbDom S S') :=
  (𝔮.continuousOn_res_var S h).isOpen_inter_preimage (D.chart S).isOpen_varDom (𝔮.isOpen_retr_U S')

theorem zero_mem_varbDom : (0 : (D.chart S).Var 0) ∈ 𝔮.varbDom S S' := by
  refine ⟨(D.chart S).zero_mem_varDom, ?_⟩
  change 𝔮.res ((D.chart S).var 0) ∈ (𝔮.D'.chart S').retr.U
  rw [(D.chart S).var_zero, 𝔮.res_center S S']
  exact (𝔮.D'.chart S').retr.retract_subset (𝔮.D'.chart S').center_mem

theorem varb_zero : 𝔮.varb S S' 0 = (𝔮.D'.chart S').center := by
  rw [varb, (D.chart S).var_zero, 𝔮.res_center S S']
  exact (𝔮.D'.chart S').retr.apply_eq_self_of_mem_retract (𝔮.D'.chart S').center_mem

theorem isScSmooth_varb (h : D.v₀ ∈ (ZSp δ hB N).smooth) : IsScSmooth (E := (D.chart S).Var) (F := (𝔮.D'.chart S').Sp) (𝔮.varbDom S S') (𝔮.varb S S') := by
  have h0 := (relOpen_univ' (𝔮.isOpen_varbDom S S' h)).isScDomain
  have h1 := ((D.chart S).isScSmooth_var h).of_subset h0 inter_subset_left
  have h2 : IsScSmooth (E := (D.chart S).Var) (F := (𝔮.D'.chart S').Sp) (𝔮.varbDom S S') (fun u => 𝔮.res ((D.chart S).var u)) := IsScSmooth.comp h0 (isScDomain_univ _) 𝔮.isScSmooth_res h1 (mapsTo_univ _ _)
  exact IsScSmooth.comp h0 (𝔮.D'.chart S').retr.isScDomain (𝔮.D'.chart S').retr.isScSmooth h2 fun u hu => hu.2

include S in
/-- The centre of the part is smooth. -/
theorem center_smooth' (h : D.v₀ ∈ (ZSp δ hB N).smooth) : (𝔮.D'.chart S').center ∈ (𝔮.D'.chart S').Sp.smooth := by
  refine ((𝔮.D'.chart S').Sp.mem_smooth_iff).2 fun m => ?_
  obtain ⟨y, hy⟩ := ((D.chart S).Sp.mem_smooth_iff).1 ((D.chart S).center_smooth h) m
  have h1 := (IsScSmooth.isSc1 𝔮.isScSmooth_res).isSc0.toBase_levelMap (x := y) (mem_univ _)
  exact ⟨_, h1.trans ((congrArg 𝔮.res hy).trans (𝔮.res_center S S'))⟩

variable (σ : 𝔮.D'.𝓕.DefPar →L[ℝ] D.𝓕.DefPar)

/-- **The operator `Σ`** which puts the variations of the part into the building: the extension by `0`, and `σ` on the deformations of the domain. -/
def sigOp : ScOperator (𝔮.D'.chart S').Sp (D.chart S).Var :=
  ScOperator.prodMap ((ScOperator.prodMap (ScOperator.ofConst (LinearMap.toContinuousLinearMap 𝔮.agree.extA)) (𝔮.agree.extZ hC hB 𝔮.hR N)).comp
    (ScBanach.prodSndOp (ScBanach.const (Fin C.top → ℝ)) ((ScBanach.const (FloorNode C → ℂ)).prod (ZSp δ hC N)))) (ScOperator.ofConst σ)

theorem center_add_sigOp (q : (𝔮.D'.chart S').Sp 0) : (D.chart S).center + (D.chart S).ins 0 (𝔮.sigOp S S' σ 0 (q - (𝔮.D'.chart S').center)) = 𝔮.put σ q := by
  refine Prod.ext (Prod.ext (add_zero _) (Prod.ext ?_ rfl)) ?_
  · exact (zero_add _).trans (congrArg 𝔮.agree.extA (sub_zero (G := FloorNode C → ℂ) q.1.2.1))
  · exact (zero_add _).trans (congrArg σ (sub_zero (G := 𝔮.D'.𝓕.DefPar) q.2))

variable {I₁ : Type} [Fintype I₁] {Y₁ : I₁ → NodalSurface 0} {C₁ : BuildingData H (NodedSurface.sigma Y₁)} {hC₁ : C₁.IsBuilding 3 (δ.δ 0).δ} {e₁ : (NodedSurface.sigma Y₁).S → (NodedSurface.sigma Y).S} (𝔮₁ : D.Part hC₁ e₁) (S₁ : 𝔮₁.D'.Dom hβ)

/-- The derivative of the variations of a part `C₁` along the variations of the part `C`. -/
theorem scDeriv_varb_of_put (h : D.v₀ ∈ (ZSp δ hB N).smooth) {c' : (𝔮.D'.chart S').Sp 1} (hc' : (𝔮.D'.chart S').Sp.toBase 1 c' = (𝔮.D'.chart S').center) {g' : (𝔮.D'.chart S').Sp 0 → (𝔮₁.D'.chart S₁).Sp 0} (hg' : IsScSmooth univ g')
    (hq : ∀ q ∈ (𝔮.D'.chart S').O, 𝔮.put σ q ∈ (D.chart S).retr.U → 𝔮₁.res ((D.chart S).retr (𝔮.put σ q)) ∈ (𝔮₁.D'.chart S₁).retr.U → (𝔮₁.D'.chart S₁).retr (𝔮₁.res ((D.chart S).retr (𝔮.put σ q))) = g' q) (ζ : (𝔮.D'.chart S').Sp 0) :
    scDeriv (E := (D.chart S).Var) (F := (𝔮₁.D'.chart S₁).Sp) (𝔮₁.varbDom S S₁) (𝔮₁.varb S S₁) 0 (𝔮.sigOp S S' σ 0 (scDeriv (𝔮.D'.chart S').retr.U (𝔮.D'.chart S').retr c' ζ)) = scDeriv univ g' c' (scDeriv (𝔮.D'.chart S').retr.U (𝔮.D'.chart S').retr c' ζ) := by
  have h1 : (𝔮.D'.chart S').Sp.toBase 1 c' ∈ (𝔮.D'.chart S').retr.retract := by rw [hc']; exact (𝔮.D'.chart S').center_mem
  have h2 : (𝔮.D'.chart S').Sp.toBase 1 c' ∈ (𝔮.D'.chart S').Sp.smooth := by rw [hc']; exact 𝔮.center_smooth' S S' h
  refine scDeriv_comp_section (𝔮₁.isOpen_varbDom S S₁ h) (𝔮₁.zero_mem_varbDom S S₁) (𝔮₁.isScSmooth_varb S S₁ h) (𝔮.D'.chart S').retr (𝔮.isOpen_retr_U S') h1 h2 (𝔮.sigOp S S' σ) hg' (fun ξ hξ hU => ?_) ζ
  rw [hc'] at hξ hU ⊢
  have h3 := (𝔮.D'.chart S').retr.apply_mem_retract hξ
  have h4 := 𝔮.center_add_sigOp S S' σ ((𝔮.D'.chart S').retr ((𝔮.D'.chart S').center + ξ))
  have h5 : 𝔮.put σ ((𝔮.D'.chart S').retr ((𝔮.D'.chart S').center + ξ)) ∈ (D.chart S).retr.U := h4 ▸ hU.1
  have h6 : (D.chart S).var (𝔮.sigOp S S' σ 0 ((𝔮.D'.chart S').retr ((𝔮.D'.chart S').center + ξ) - (𝔮.D'.chart S').center)) = (D.chart S).retr (𝔮.put σ ((𝔮.D'.chart S').retr ((𝔮.D'.chart S').center + ξ))) := congrArg (D.chart S).retr h4
  have h7 : 𝔮₁.res ((D.chart S).retr (𝔮.put σ ((𝔮.D'.chart S').retr ((𝔮.D'.chart S').center + ξ)))) ∈ (𝔮₁.D'.chart S₁).retr.U := (congrArg (fun p => 𝔮₁.res p ∈ (𝔮₁.D'.chart S₁).retr.U) h6).mp hU.2
  exact (congrArg (fun p => (𝔮₁.D'.chart S₁).retr (𝔮₁.res p)) h6).trans (hq _ h3 h5 h7)

/-- **The derivative of `varb` along `Σ τ` is `τ`**, for a tangent vector `τ` at the centre of the part. -/
theorem scDeriv_varb_sigOp (h : D.v₀ ∈ (ZSp δ hB N).smooth) (hσ : ∀ w, 𝔮.lam (σ w) = w) {c' : (𝔮.D'.chart S').Sp 1} (hc' : (𝔮.D'.chart S').Sp.toBase 1 c' = (𝔮.D'.chart S').center) (ζ : (𝔮.D'.chart S').Sp 0) :
    scDeriv (E := (D.chart S).Var) (F := (𝔮.D'.chart S').Sp) (𝔮.varbDom S S') (𝔮.varb S S') 0 (𝔮.sigOp S S' σ 0 (scDeriv (𝔮.D'.chart S').retr.U (𝔮.D'.chart S').retr c' ζ)) = scDeriv (𝔮.D'.chart S').retr.U (𝔮.D'.chart S').retr c' ζ := by
  rw [𝔮.scDeriv_varb_of_put S S' σ 𝔮 S' h hc' (isScSmooth_id (isScDomain_univ _)) fun q hq h1 h2 => 𝔮.retr_res_retr_put_self S S' σ hσ hq h1 h2]
  exact DFunLike.congr_fun ((ScOperator.id (𝔮.D'.chart S').Sp).scDeriv_eq (isScDomain_univ _) (mem_univ _)) _

/-- **The derivative of `varb` for a disjoint part along `Σ τ` is `0`.** -/
theorem scDeriv_varb_sigOp_of_disjoint (h : D.v₀ ∈ (ZSp δ hB N).smooth) (hd : Disjoint (range e₁) (range e)) (hσ : ∀ w, 𝔮.lam (σ w) = w) (hσ₁ : ∀ w, 𝔮₁.lam (σ w) = 0) {c' : (𝔮.D'.chart S').Sp 1} (hc' : (𝔮.D'.chart S').Sp.toBase 1 c' = (𝔮.D'.chart S').center) (ζ : (𝔮.D'.chart S').Sp 0) :
    scDeriv (E := (D.chart S).Var) (F := (𝔮₁.D'.chart S₁).Sp) (𝔮₁.varbDom S S₁) (𝔮₁.varb S S₁) 0 (𝔮.sigOp S S' σ 0 (scDeriv (𝔮.D'.chart S').retr.U (𝔮.D'.chart S').retr c' ζ)) = 0 := by
  rw [𝔮.scDeriv_varb_of_put S S' σ 𝔮₁ S₁ h hc' (isScSmooth_const_of_mem_smooth (isScDomain_univ _) (𝔮₁.center_smooth' S S₁ h)) fun q hq h1 h2 => 𝔮.retr_res_retr_put_of_disjoint 𝔮₁ S S' S₁ σ hd hσ hσ₁ hq h1 h2]
  exact scDeriv_const_apply (𝔮₁.center_smooth' S S₁ h) _ _

end PreChart.Part

/-! ## 4. All pieces of a building together -/

namespace PieceSystem

variable {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {N : ℕ} {L : BaseLoops B N} {R : TargetProj L} {D : PreChart δ B hB L R} {𝒥 : Type} [Finite 𝒥] (𝔓 : PieceSystem hB 𝒥)

theorem disjoint_range {b b' : 𝒥} (h : b' ≠ b) : Disjoint (range (𝔓.e b')) (range (𝔓.e b)) :=
  disjoint_left.2 fun _ ⟨y, hy⟩ ⟨y', hy'⟩ => h (𝔓.disj _ _ _ _ (hy.trans hy'.symm))

/-- **Compatible charts at a building and at all its pieces**, as parts. -/
theorem exists_parts [CompactSpace Q] {β : ℝ → ℝ} (hβ : IsCutoff β) : ∃ (N : ℕ) (L : BaseLoops B N) (R : TargetProj L) (D : PreChart δ B hB L R) (ρ : ℝ) (𝔮 : ∀ b, D.Part (𝔓.hC b) (𝔓.e b)),
    D.𝓕.IsNat ρ ∧ Nonempty (D.Dom hβ) ∧ ∀ b, Nonempty ((𝔮 b).D'.Dom hβ) := by
  obtain ⟨N, L, R, D, ρ, D', h1, -, h3, h4⟩ := 𝔓.exists_charts hβ
  refine ⟨N, L, R, D, ρ, fun b => ⟨𝔓.hR b, 𝔓.i b, 𝔓.agree b, 𝔓.part b, 𝔓.top b, fun y => (𝔓.not_cyl b y).2, D' b, (h4 b).1, (h4 b).1.par.choose, (h4 b).1.par.choose_spec.choose, (h4 b).1.par.choose_spec.choose_spec.choose, (h4 b).1.par.choose_spec.choose_spec.choose_spec⟩, h1, h3, fun b => (h4 b).2⟩

/-- **The tangent vectors at the pieces are attained together.** For tangent vectors `τ_b` at the centres of the charts of the pieces there is one direction `v` at the building with `D varb_b(0) v = τ_b` for all `b`. -/
theorem exists_var_tangent (𝔮 : ∀ b, D.Part (𝔓.hC b) (𝔓.e b)) {β : ℝ → ℝ} {hβ : IsCutoff β} (S : D.Dom hβ) (S' : ∀ b, (𝔮 b).D'.Dom hβ) (h : D.v₀ ∈ (ZSp δ hB N).smooth)
    {c' : ∀ b, ((𝔮 b).D'.chart (S' b)).Sp 1} (hc' : ∀ b, ((𝔮 b).D'.chart (S' b)).Sp.toBase 1 (c' b) = ((𝔮 b).D'.chart (S' b)).center)
    (τ : ∀ b, ((𝔮 b).D'.chart (S' b)).Sp 0) (hτ : ∀ b, τ b ∈ range (scDeriv ((𝔮 b).D'.chart (S' b)).retr.U ((𝔮 b).D'.chart (S' b)).retr (c' b))) :
    ∃ v : (D.chart S).Var 0, ∀ b, scDeriv (E := (D.chart S).Var) (F := ((𝔮 b).D'.chart (S' b)).Sp) ((𝔮 b).varbDom S (S' b)) ((𝔮 b).varb S (S' b)) 0 v = τ b := by
  classical
  have := Fintype.ofFinite 𝒥
  rcases isEmpty_or_nonempty 𝒥 with hE | ⟨⟨b₀⟩⟩
  · exact ⟨0, fun b => hE.elim b⟩
  choose σ hσ using exists_defPar_ext (q := fun c => ((𝔮 b₀).nat c).choose) (fun b => (𝔮 b).defr) (fun b => (𝔓.hR b).emb.injective) 𝔓.disj
  choose ζ hζ using hτ
  refine ⟨∑ b, (𝔮 b).sigOp S (S' b) (σ b) 0 (τ b), fun b => ?_⟩
  rw [map_sum, Finset.sum_eq_single b]
  · rw [← hζ b]
    exact (𝔮 b).scDeriv_varb_sigOp S (S' b) (σ b) h (fun w => (hσ b w).1) (hc' b) (ζ b)
  · intro b' _ hb
    rw [← hζ b']
    exact (𝔮 b').scDeriv_varb_sigOp_of_disjoint S (S' b') (σ b') (𝔮 b) (S' b) h (𝔓.disjoint_range hb.symm) (fun w => (hσ b' w).1) (fun w => (hσ b' w).2 b hb.symm) (hc' b') (ζ b')
  · exact fun hb => absurd (Finset.mem_univ b) hb

end PieceSystem

end SFT
