import GWMemoir.Torus4ZF3
import GWMemoir.Torus4NodeFibChart

/-!
# Local strong bundle isomorphisms through single charts, pull-backs along open inclusions, and
the identity of the fibre blocks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98,
Proposition 3.39), read through the 2021 book, Definitions 2.6.4–2.6.8, for the bundle data
`ι*K → O_q` of the nodal charts (`GWMemoir.Torus4NodeB`).

* `t4zh_isScSmoothOn_amb`: a map between M-polyfolds with single charts of source `univ` is
  sc-smooth on an open set where, read in the charts, it agrees with an sc-smooth map of the
  ambient spaces.
* `t4zh_pb_iso`, `t4zh_pb_inv`: over an sc-diffeomorphism `f : U → V`, the projection
  `f*Y → Y` and its inverse `y ↦ (f⁻¹(P y), y)` are local strong bundle isomorphisms
  (`MBLocIso`).
* `t4zhσ`, **`t4zh_ι_diffeo`**: the inclusion `ι : O_q → O` is an sc-diffeomorphism onto the
  open set `{x ∈ O : ‖v‖ < r_q}`.
* `t4zhFOp`: for two nodal data on one common atlas, the identity of the blocks of the fibres
  `H^{2,δ₀}` as an sc-operator; **`t4zh_rho_comm`**: it commutes with `ρ_a`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Neck (isCutoff_stdCutoff)

/-! ## 1. Sc-smoothness through single charts -/

section Amb

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [ParacompactSpace X]
  [T2Space Y] [ParacompactSpace Y] {P : MPolyfold X} {Q : MPolyfold Y}

/-- **Sc-smoothness through single charts with an ambient map**: if the charts `φ`, `ψ` have
source `univ` and `ψ ∘ f = g ∘ φ` on the open set `U` for an sc-smooth `g` of the ambient
spaces, then `f` is sc-smooth on `U`. -/
theorem t4zh_isScSmoothOn_amb {φ : MChart X} {ψ : MChart Y} (hφ : P.IsChart φ)
    (hψ : Q.IsChart ψ) (hφs : φ.toPartialEquiv.source = univ)
    (hψs : ψ.toPartialEquiv.source = univ) {f : X → Y} {U : Set X}
    (hU : IsOpen U) {g : φ.model.E 0 → ψ.model.E 0}
    (hg : IsScSmooth (univ : Set (φ.model.E 0)) g) (hfg : ∀ x ∈ U, ψ (f x) = g (φ x)) :
    P.IsScSmoothOn Q f U := by
  have hgc : Continuous g := continuousOn_univ.1 (hg 0).continuousOn_base
  have hφa : ∀ x, x ∈ φ.source := fun x => by
    change x ∈ φ.toPartialEquiv.source; rw [hφs]; trivial
  have hψa : ∀ y, y ∈ ψ.source := fun y => by
    change y ∈ ψ.toPartialEquiv.source; rw [hψs]; trivial
  have hψm : ∀ y, ψ y ∈ ψ.model.O := fun y => ψ.mapsTo_model _ (hψa y)
  have hcont : ContinuousOn f U := by
    have h1 : ContinuousOn (fun x => ψ.symm (g (φ x))) U := by
      refine ψ.continuousOn_invFun.comp (hgc.comp_continuousOn
        (φ.continuousOn_toFun.mono ?_)) ?_
      · rw [hφs]; exact subset_univ _
      · intro x hx
        change g (φ x) ∈ ψ.model.O
        rw [← hfg x hx]
        exact hψm _
    refine h1.congr fun x hx => ?_
    change f x = ψ.symm (g (φ x))
    rw [← hfg x hx, ψ.symm_apply_apply (hψa _)]
  refine MPolyfold.IsScSmoothOn.of_exists_charts hU hcont fun x hx =>
    ⟨φ, ψ, U, hφ, hψ, hU, hx, fun y hy => ⟨hy, hφa y⟩, fun _ _ => hψa _, ?_⟩
  refine (isScSmoothRetractMap_of_isScSmooth_univ hg ?_).congr ?_
  · rintro _ ⟨y, hy, rfl⟩
    rw [← hfg y hy]
    exact hψm _
  · rintro _ ⟨y, hy, rfl⟩
    change g (φ y) = ψ (f (φ.symm (φ y)))
    rw [φ.symm_apply_apply (hφa y), hfg y hy]

end Amb

/-! ## 2. Pull-backs along sc-diffeomorphisms -/

section Pb

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]
  {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] {PZ : MPolyfold Z}
  {f : Z → X} [ParacompactSpace (pullbackSpace P f)]

/-- **The projection `f*Y → Y` over an sc-diffeomorphism `f : U → V`** is a local strong bundle
isomorphism. -/
theorem t4zh_pb_iso (B : StrongBundle PX P) (hf : PZ.IsScSmoothMap PX f) {σ : X → Z}
    {U : Set Z} {V : Set X} (hd : PZ.IsScDiffeoOn PX f σ U V) (z₀ : Z) :
    MBLocIso (B.pullback hf) B f (pullbackProj' P f) U V :=
  MBLocIso.of_isoOn (B.isStrongBundleIsoOn_pullbackProj' hf hd z₀)

open scoped Classical in
/-- The inverse `y ↦ (σ(P y), y)` of `f*Y → Y` over `V`, with the junk value `k₀`. -/
def t4zhPbInv (σ : X → Z) (V : Set X) (hσ : ∀ x ∈ V, f (σ x) = x) (k₀ : pullbackSpace P f)
    (y : Y) : pullbackSpace P f :=
  if h : P y ∈ V then ⟨(σ (P y), y), (hσ _ h).symm⟩ else k₀

lemma t4zhPbInv_of {σ : X → Z} {V : Set X} (hσ : ∀ x ∈ V, f (σ x) = x)
    (k₀ : pullbackSpace P f) {y : Y} (hy : P y ∈ V) :
    (t4zhPbInv σ V hσ k₀ y : Z × Y) = (σ (P y), y) := by
  unfold t4zhPbInv; rw [dif_pos hy]

/-- **The inverse of the projection `f*Y → Y` over an sc-diffeomorphism `f : U → V`** is a
local strong bundle isomorphism covering `f⁻¹`. -/
theorem t4zh_pb_inv (B : StrongBundle PX P) (hf : PZ.IsScSmoothMap PX f) {σ : X → Z}
    {U : Set Z} {V : Set X} (hd : PZ.IsScDiffeoOn PX f σ U V) (k₀ : pullbackSpace P f) :
    MBLocIso B (B.pullback hf) σ (t4zhPbInv σ V hd.right_inv k₀) V U := by
  refine (t4zh_pb_iso B hf hd k₀.1.1).symm_of hd.mapsTo_inv hd.right_inv (fun y hy => ?_)
    fun y hy => ?_
  · change ((t4zhPbInv σ V hd.right_inv k₀ y : Z × Y)).1 ∈ U
    rw [t4zhPbInv_of hd.right_inv k₀ hy]
    exact hd.mapsTo_inv hy
  · change ((t4zhPbInv σ V hd.right_inv k₀ y : Z × Y)).2 = y
    rw [t4zhPbInv_of hd.right_inv k₀ hy]

end Pb

/-! ## 3. The inclusion `O_q → O` onto an open set -/

section Incl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

local notation "OQ" => saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
local notation "OQS" => saQCoreSet q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
local notation "OO" => saO J hsm G δ h0 hmono hA hδ hδ0 hG
local notation "QP" => saQPoly q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff
local notation "ιQ" => t4nbι q J hsm G δ h0 hmono hA hδ hδ0 hG

/-- The image of `O_q` in `O`: `{x ∈ O : ‖v‖ < r_q}`. -/
def t4zhR : Set OO := {x | ‖(x : linFamDom (secScN J hsm G δ h0 hmono hA hδ hδ0 hG) 0).2‖ <
  saQRad (E := E) q}

lemma isOpen_t4zhR : IsOpen (t4zhR q J hsm G δ h0 hmono hA hδ hδ0 hG) :=
  isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_subtype_val)) continuous_const

lemma t4zhR_mem {x : OO} (hx : x ∈ t4zhR q J hsm G δ h0 hmono hA hδ hδ0 hG) :
    (x : linFamDom (secScN J hsm G δ h0 hmono hA hδ hδ0 hG) 0) ∈ OQS :=
  t4nf_mem_OQ q J hsm G δ h0 hmono hA hδ hδ0 hG x.2 hx

open scoped Classical in
/-- **The inverse of the inclusion** `O_q → O` on `{‖v‖ < r_q}` (the base point elsewhere). -/
def t4zhσ (x : OO) : ULift.{1} OQ :=
  if h : (x : linFamDom (secScN J hsm G δ h0 hmono hA hδ hδ0 hG) 0) ∈ OQS then ULift.up ⟨x, h⟩
  else ULift.up (saQCore0 q J hsm G δ h0 hmono hA hδ hδ0 hG isCutoff_stdCutoff)

lemma t4zhσ_val {x : OO} (hx : (x : linFamDom (secScN J hsm G δ h0 hmono hA hδ hδ0 hG) 0) ∈ OQS) :
    (t4zhσ q J hsm G δ h0 hmono hA hδ hδ0 hG x).down.1 = x := by
  unfold t4zhσ; rw [dif_pos hx]

lemma t4zhσ_ι (x : ULift.{1} OQ) :
    t4zhσ q J hsm G δ h0 hmono hA hδ hδ0 hG (ιQ x) = x :=
  ULift.ext _ _ (Subtype.ext (t4zhσ_val q J hsm G δ h0 hmono hA hδ hδ0 hG x.down.2))

lemma t4zh_ισ {x : OO} (hx : x ∈ t4zhR q J hsm G δ h0 hmono hA hδ hδ0 hG) :
    ιQ (t4zhσ q J hsm G δ h0 hmono hA hδ hδ0 hG x) = x :=
  Subtype.ext (t4zhσ_val q J hsm G δ h0 hmono hA hδ hδ0 hG
    (t4zhR_mem q J hsm G δ h0 hmono hA hδ hδ0 hG hx))

/-- **The inclusion `ι : O_q → O` is an sc-diffeomorphism onto `{x ∈ O : ‖v‖ < r_q}`**, with
inverse `t4zhσ`: in the single charts both maps are the identity of `ℂ ⊕ H^{3,δ₀}_c`. -/
theorem t4zh_ι_diffeo :
    (QP).IsScDiffeoOn (saBase J hsm G δ h0 hmono hA hδ hδ0 hG) ιQ
      (t4zhσ q J hsm G δ h0 hmono hA hδ hδ0 hG) univ (t4zhR q J hsm G δ h0 hmono hA hδ hδ0 hG) where
  isScSmoothOn := t4nbι_isScSmoothMap q J hsm G δ h0 hmono hA hδ hδ0 hG
  isScSmoothOn_inv := by
    refine t4zh_isScSmoothOn_amb (isChart_retractChart _ _) ((QP).isChart_of_mem (mem_singleton _))
      rfl rfl (isOpen_t4zhR q J hsm G δ h0 hmono hA hδ hδ0 hG) (g := _root_.id)
      (isScSmooth_id (isScDomain_univ _)) fun x hx => ?_
    exact t4zhσ_val q J hsm G δ h0 hmono hA hδ hδ0 hG
      (t4zhR_mem q J hsm G δ h0 hmono hA hδ hδ0 hG hx)
  mapsTo x _ := x.down.2.2
  mapsTo_inv _ _ := mem_univ _
  left_inv x _ := t4zhσ_ι q J hsm G δ h0 hmono hA hδ hδ0 hG x
  right_inv _ hx := t4zh_ισ q J hsm G δ h0 hmono hA hδ hδ0 hG hx

end Incl

/-! ## 4. The identity of the fibre blocks between two charts on one common atlas -/

section FibOp

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)

/-- `ρ_a` on level `m` of the fibre of the nodal chart with data `c`. -/
abbrev t4zhRho (c : T4gNode L) (m : ℕ) (a : ℂ) :=
  saFLvl (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
    c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG m a

variable (c₀ : T4gNode L) (q₁ q₂ : TorusQ L)

/-- The identity of the blocks of the fibres `H^{2,δ₀}`, from the chart at `q` to the datum
`c₀`, an sc-operator (one closed subspace, `t4zf_fibreSpace_eq`). -/
def t4zhTo (q : TorusQ L) : ScOperator (t4zfSF L hsq (c₀.t4zMove L q)) (t4zfSF L hsq c₀) :=
  t4zSubOp (fibreBlocks c₀.A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1)
    (t4zf_fibreSpace_eq c₀.A (nodeQ_c q) hsq _ _ _) _ _

/-- The identity of the blocks of the fibres, from `c₀` to the chart at `q`. -/
def t4zhFr (q : TorusQ L) : ScOperator (t4zfSF L hsq c₀) (t4zfSF L hsq (c₀.t4zMove L q)) :=
  t4zSubOp (fibreBlocks (c₀.t4zMove L q).A nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1)
    (t4zf_fibreSpace_eq c₀.A (nodeQ_c q) hsq _ _ _).symm _ _

/-- **The identity of the blocks of the fibres** `H^{2,δ₀}` of two nodal charts on one common
atlas, an sc-operator, through the fibre of `c₀`. -/
def t4zhFOp : ScOperator (t4zfSF L hsq (c₀.t4zMove L q₁)) (t4zfSF L hsq (c₀.t4zMove L q₂)) :=
  (t4zhFr L hsq c₀ q₂).comp (t4zhTo L hsq c₀ q₁)

lemma t4zhTo_val (q : TorusQ L) (m : ℕ) (x : (t4zfSF L hsq (c₀.t4zMove L q)) m) :
    (t4zhTo L hsq c₀ q m x).1 = x.1 := by
  unfold t4zhTo t4zSubOp
  exact ContinuousLinearMap.coe_codRestrict_apply _ _ _ x

lemma t4zhFr_val (q : TorusQ L) (m : ℕ) (x : (t4zfSF L hsq c₀) m) :
    (t4zhFr L hsq c₀ q m x).1 = x.1 := by
  unfold t4zhFr t4zSubOp
  exact ContinuousLinearMap.coe_codRestrict_apply _ _ _ x

lemma t4zhTo_Fr (q : TorusQ L) (m : ℕ) (x : (t4zfSF L hsq c₀) m) :
    t4zhTo L hsq c₀ q m (t4zhFr L hsq c₀ q m x) = x :=
  Subtype.ext ((t4zhTo_val L hsq c₀ q m _).trans (t4zhFr_val L hsq c₀ q m x))

lemma t4zhFr_To (q : TorusQ L) (m : ℕ) (x : (t4zfSF L hsq (c₀.t4zMove L q)) m) :
    t4zhFr L hsq c₀ q m (t4zhTo L hsq c₀ q m x) = x :=
  Subtype.ext ((t4zhFr_val L hsq c₀ q m _).trans (t4zhTo_val L hsq c₀ q m x))

lemma t4zhTo_injective (q : TorusQ L) (m : ℕ) : Function.Injective (t4zhTo L hsq c₀ q m) :=
  fun x y h => by rw [← t4zhFr_To L hsq c₀ q m x, h, t4zhFr_To]

lemma t4zhFOp_apply (m : ℕ) (x : (t4zfSF L hsq (c₀.t4zMove L q₁)) m) :
    t4zhFOp L hsq c₀ q₁ q₂ m x = t4zhFr L hsq c₀ q₂ m (t4zhTo L hsq c₀ q₁ m x) := rfl

lemma t4zhTo_FOp (m : ℕ) (x : (t4zfSF L hsq (c₀.t4zMove L q₁)) m) :
    t4zhTo L hsq c₀ q₂ m (t4zhFOp L hsq c₀ q₁ q₂ m x) = t4zhTo L hsq c₀ q₁ m x := by
  rw [t4zhFOp_apply, t4zhTo_Fr]

lemma t4zhFOp_inv (m : ℕ) (x : (t4zfSF L hsq (c₀.t4zMove L q₁)) m) :
    t4zhFOp L hsq c₀ q₂ q₁ m (t4zhFOp L hsq c₀ q₁ q₂ m x) = x := by
  apply t4zhTo_injective L hsq c₀ q₁ m
  rw [t4zhTo_FOp, t4zhTo_FOp]

/-- **`ρ_a` read in the blocks of `c₀`**: the identity of the blocks carries `ρ_a` of the chart at
`q` to `ρ_a` of `c₀` (the same map of the blocks). -/
theorem t4zh_rho_to (q : TorusQ L) (m : ℕ) (a : ℂ) (x : (t4zfSF L hsq (c₀.t4zMove L q)) m) :
    t4zhTo L hsq c₀ q m (t4zhRho L hsq (c₀.t4zMove L q) m a x) =
      t4zhRho L hsq c₀ m a (t4zhTo L hsq c₀ q m x) := by
  apply Subtype.ext
  rw [t4zhTo_val]
  by_cases h : GlueSmall c₀.hG a
  · have h' : GlueSmall (c₀.t4zMove L q).hG a := h
    rw [saFLvl_val _ _ _ _ _ _ _ _ _ _ h' m x, saFLvl_val _ _ _ _ _ _ _ _ _ _ h m, t4zhTo_val]
    rfl
  · have h' : ¬ GlueSmall (c₀.t4zMove L q).hG a := h
    rw [saFLvl_not _ _ _ _ _ _ _ _ _ _ h' m x, saFLvl_not _ _ _ _ _ _ _ _ _ _ h m, t4zhTo_val]

/-- **The identity of the blocks commutes with `ρ_a`.** -/
theorem t4zh_rho_comm (m : ℕ) (a : ℂ) (x : (t4zfSF L hsq (c₀.t4zMove L q₁)) m) :
    t4zhFOp L hsq c₀ q₁ q₂ m (t4zhRho L hsq (c₀.t4zMove L q₁) m a x) =
      t4zhRho L hsq (c₀.t4zMove L q₂) m a (t4zhFOp L hsq c₀ q₁ q₂ m x) := by
  apply t4zhTo_injective L hsq c₀ q₂ m
  rw [t4zhTo_FOp, t4zh_rho_to, t4zh_rho_to, t4zhTo_FOp]

end FibOp

end GWMemoir
