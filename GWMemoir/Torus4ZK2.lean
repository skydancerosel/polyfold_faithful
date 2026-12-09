import GWMemoir.Torus4ZK1

/-!
# The fibre part of a nodal chart over `a ≠ 0` from two families of sc-operators

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.3 (Lemma 3.17,
pp. 72–74) with Theorem 2.55 (p. 56) for the fibres, and §3.6 (Proposition 3.39, p. 98), for the
strong bundle `K → O` of a nodal chart (`saBundle`, fibre `{ξ ∈ F | ρ_a ξ = ξ}`,
`GWMemoir.SaFredBundle`).

Over the parameters `B` of two families of sc-operators `Φ(a) : F → F'` and `Γ(a) : F' → F` in
the class `IsScFam n` for every `n`, with `ρ_a Γ(a) Φ(a) ξ = ξ` on the fibre and
`Φ(a) ρ_a Γ(a) w = w`, the map

  `((a, v), ξ) ↦ ((a, v), Φ(a) ξ)`

from `K` to the trivial bundle `O × F'₀` is a local strong bundle isomorphism over the identity of
`{x ∈ O : a ∈ B}`, with inverse `((a, v), w) ↦ ((a, v), ρ_a Γ(a) w)`.

* `t4zkTB`: the trivial bundle `O × F'₀ = f*(E₀ ◁ F') → O` along the constant map `f = 0`
  (as `cpData` over a uniformizer, `GWMemoir.TorusBundle`), and its chart `t4zkTChart` of source
  `univ`, `(x, (0, w)) ↦ (x, w)`.
* `t4zkA`, `t4zkAi`: the two maps; **`t4zk_A_locIso`**: the `MBLocIso`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir.Neck
open Neck (isCutoff_stdCutoff)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. Sc-operators on level `1` -/

/-- For `ξ` on level `1`, `T₁ ξ¹ = (T₀ ξ)¹` (`ξ¹` the level-`1` vector of `ξ`). -/
lemma t4zk_invFun_toBase {X Y : ScBanach} (T : ScOperator X Y) {ξ : X 0}
    (hξ : ξ ∈ range (X.toBase 1)) :
    Function.invFun (Y.toBase 1) (T 0 ξ) = T 1 (Function.invFun (X.toBase 1) ξ) := by
  have hw : X.toBase 1 (Function.invFun (X.toBase 1) ξ) = ξ := Function.invFun_eq hξ
  have h2 : T 0 ξ = Y.toBase 1 (T 1 (Function.invFun (X.toBase 1) ξ)) :=
    (congrArg _ hw.symm).trans (T.toBase_comm 1 _).symm
  rw [h2]
  exact Function.leftInverse_invFun (Y.toBase_injective 1) _

section Triv

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (c : T4gNode L) (E' F' : ScBanach)

/-! ## 2. The trivial bundle `O × F'₀` and its chart -/

/-- The constant map `O → E'₀` at `0`. -/
def t4zkF0 : t4zhO L hsq c → (univ : Set (E' 0)) := fun _ => lmPt

lemma t4zk_f0_smooth :
    (t4zhBase L hsq c).IsScSmoothMap
      (LocalBundle.basePolyfold (relOpen_of_isOpen (E := E') isOpen_univ) (lmPt (E := E')))
      (t4zkF0 L hsq c E') :=
  MPolyfold.isScSmoothMap_const ((LocalBundle.mem_smoothSet_iff _ _).2
    ((ScScale.mem_smooth_iff _).2 fun _ => ⟨0, map_zero _⟩))

/-- The total space `f*(E'₀ ◁ F') = O × F'₀`. -/
abbrev t4zkTK : Type :=
  pullbackSpace (LocalBundle.proj (U := (univ : Set (E' 0))) (F := F')) (t4zkF0 L hsq c E')

instance t4zkTK_paracompact : ParacompactSpace (t4zkTK L hsq c E' F') :=
  (iaBundle E' F').paracompactSpace_pullback (t4zhBase L hsq c) (t4zkF0 L hsq c E')

/-- **The trivial bundle `O × F'₀ → O`**, the pull-back of `E'₀ ◁ F'` along `f = 0`. -/
abbrev t4zkTB := (iaBundle E' F').pullback (t4zk_f0_smooth L hsq c E')

/-- The chart data: the chart of `O` and the chart of `E'₀ ◁ F'`. -/
def t4zkD : PullbackChartData
    (LocalBundle.basePolyfold (relOpen_of_isOpen (E := E') isOpen_univ) (lmPt (E := E')))
    (LocalBundle.proj (U := (univ : Set (E' 0))) (F := F')) (t4zhBase L hsq c)
    (t4zkF0 L hsq c E') where
  c := LocalBundle.chart (F := F') (relOpen_of_isOpen (E := E') isOpen_univ) lmPt
  ψ := retractChart (saO_isScRetract (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights
    nodeWeights_spec.1.le nodeWeights_spec.2.1 c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG)
    (saO0 (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
      c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG)
  isChart := isChart_retractChart _ _
  mapsTo _ _ := mem_univ _
  RZ := saRet (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG
  RZ_retract := rfl
  smooth := isScSmoothRetractMap_of_isScSmooth_univ
    (isScSmooth_const_of_mem_smooth (isScDomain_univ _) ((ScScale.mem_smooth_iff _).2 fun _ => ⟨0, map_zero _⟩))
    fun _ _ => mem_univ _

/-- The base point of `O × F'₀`. -/
def t4zkT0 : t4zkTK L hsq c E' F' :=
  ⟨(saO0 (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
    c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG, (lmPt, 0)), rfl⟩

lemma t4zkD_mem :
    (t4zkD L hsq c E' F').toChart (t4zkT0 L hsq c E' F') ∈ (t4zkTB L hsq c E' F').atlas.charts :=
  (iaBundle E' F').toChart_mem_pullback_atlas (t4zk_f0_smooth L hsq c E') (mem_singleton _) _

/-- **The chart of `O × F'₀`**: `(x, (0, w)) ↦ (x, w)`, of source `univ`. -/
abbrev t4zkTChart :=
  ((t4zkD L hsq c E' F').toChart (t4zkT0 L hsq c E' F')).toMChart (t4zkTB L hsq c E' F').continuous

lemma t4zkTChart_isChart : (t4zkTB L hsq c E' F').toMPolyfold0.IsChart (t4zkTChart L hsq c E' F') :=
  (t4zkTB L hsq c E' F').isChart_toMChart (t4zkD_mem L hsq c E' F')

lemma t4zkTChart_source : (t4zkTChart L hsq c E' F').toPartialEquiv.source = univ :=
  eq_univ_of_forall fun _ => mem_univ _

lemma t4zkTChart_apply (t : t4zkTK L hsq c E' F') :
    t4zkTChart L hsq c E' F' t = ((t.1.1 : linFamDom (t4zSE L hsq c) 0), t.1.2.2) := rfl

lemma t4zkT_fst (t : t4zkTK L hsq c E' F') : t.1.2.1 = lmPt := t.2

lemma t4zkT_mem_one {t : t4zkTK L hsq c E' F'} :
    t ∈ (t4zkTB L hsq c E' F').oneSet ↔ t.1.2.2 ∈ range (F'.toBase 1) := by
  rw [(iaBundle E' F').mem_oneSet_pullback_iff, (iaBundle E' F').mem_oneSet_iff (mem_singleton _)
    (mem_univ _)]
  rfl

end Triv

/-! ## 3. The two maps -/

section Maps

variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {c : T4gNode L} {E' F' : ScBanach}

/-- `ρ_a` on level `m` of the fibre of `c`, as an sc-operator. -/
abbrev t4zkRhoOp (c : T4gNode L) (a : ℂ) :=
  saFOp (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
    c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG a

variable (Φ : ℂ → ScOperator (t4zfSF L hsq c) F') (Γ : ℂ → ScOperator F' (t4zfSF L hsq c))

/-- **The fibre map** `((a, v), ξ) ↦ ((a, v), Φ(a) ξ)` from `K` to `O × F'₀`. -/
def t4zkA (k : t4zhK L hsq c) : t4zkTK L hsq c E' F' :=
  ⟨(t4zhP L hsq c k, (lmPt, Φ (k : linFamDom (t4zSE L hsq c) 0 × t4zfSF L hsq c 0).1.1 0
    (k : linFamDom (t4zSE L hsq c) 0 × t4zfSF L hsq c 0).2)), rfl⟩

lemma t4zkAi_mem (t : t4zkTK L hsq c E' F') :
    (((t.1.1 : linFamDom (t4zSE L hsq c) 0)),
      t4zhRho L hsq c 0 (t.1.1 : linFamDom (t4zSE L hsq c) 0).1
        (Γ (t.1.1 : linFamDom (t4zSE L hsq c) 0).1 0 t.1.2.2)) ∈ t4zhK L hsq c :=
  mk_mem_saK _ _ _ _ _ _ _ _ _ _ t.1.1.2 (saFLvl_idem _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- **The inverse fibre map** `((a, v), w) ↦ ((a, v), ρ_a Γ(a) w)` from `O × F'₀` to `K`. -/
def t4zkAi (t : t4zkTK L hsq c E' F') : t4zhK L hsq c := ⟨_, t4zkAi_mem Γ t⟩

lemma t4zkA_P (k : t4zhK L hsq c) :
    (t4zkA (E' := E') Φ k).1.1 = t4zhP L hsq c k := rfl

lemma t4zkAi_P (t : t4zkTK L hsq c E' F') :
    t4zhP L hsq c (t4zkAi Γ t) = t.1.1 := rfl

/-- `K ∋ ((a, v), ξ)` lies on level `1` iff `ξ` does. -/
lemma t4zk_K_mem_one {k : t4zhK L hsq c} :
    k ∈ (t4zhB L hsq c).oneSet ↔
      (k : linFamDom (t4zSE L hsq c) 0 × t4zfSF L hsq c 0).2 ∈ range ((t4zfSF L hsq c).toBase 1) :=
  (t4zhB L hsq c).mem_oneSet_iff (mem_singleton _) (mem_univ _)

lemma t4zkA_mapsTo_one :
    MapsTo (t4zkA (E' := E') Φ) (t4zhB L hsq c).oneSet (t4zkTB L hsq c E' F').oneSet := by
  intro k hk
  rw [t4zk_K_mem_one] at hk
  rw [t4zkT_mem_one]
  obtain ⟨w, hw⟩ := hk
  exact ⟨Φ _ 1 w, ((Φ _).toBase_comm 1 w).trans (congrArg _ hw)⟩

lemma t4zkAi_mapsTo_one :
    MapsTo (t4zkAi Γ) (t4zkTB L hsq c E' F').oneSet (t4zhB L hsq c).oneSet := by
  intro t ht
  rw [t4zkT_mem_one] at ht
  rw [t4zk_K_mem_one]
  obtain ⟨w, hw⟩ := ht
  refine ⟨t4zhRho L hsq c 1 (t.1.1 : linFamDom (t4zSE L hsq c) 0).1
    (Γ (t.1.1 : linFamDom (t4zSE L hsq c) 0).1 1 w), ?_⟩
  refine (toBase_saFLvl _ _ _ _ _ _ _ _ _ _ _ _ _).trans (congrArg _ ?_)
  exact ((Γ _).toBase_comm 1 w).trans (congrArg _ hw)

end Maps

/-! ## 4. Sc-smoothness in the single charts -/

section Smooth

variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {c : T4gNode L} {E' F' : ScBanach}

/-- `{p : a ∈ B}` in an ambient space `(ℂ ⊕ X) ⊕ Y`. -/
def t4zkW (X Y : ScBanach) (B : Set ℂ) : Set (((linFamDom X).prod Y) 0) := {p | p.1.1 ∈ B}

lemma t4zkW_relOpen (X Y : ScBanach) {B : Set ℂ} (hB : IsOpen B) :
    IsRelOpenInQuadrant ((linFamDom X).prod Y) (univ ×ˢ univ) (t4zkW X Y B) := by
  rw [univ_prod_univ]
  exact relOpen_of_isOpen (hB.preimage (continuous_fst.comp continuous_fst))

lemma t4zkW_dom (X Y : ScBanach) {B : Set ℂ} (hB : IsOpen B) :
    IsScDomain ((linFamDom X).prod Y) (t4zkW X Y B) := by
  have h := t4zkW_relOpen X Y hB
  rw [univ_prod_univ] at h
  exact h.isScDomain

/-- The parameter `a` of `((a, v), w)`, an sc-operator. -/
def t4zkPar (X Y : ScBanach) : ScOperator ((linFamDom X).prod Y) (ScBanach.const ℂ) :=
  ((ScBanach.const ℂ).prodFstOp X).comp ((linFamDom X).prodFstOp Y)

/-- `((a, v), ξ) ↦ (a, ξ)`, an sc-operator. -/
def t4zkFg (X Y : ScBanach) : ScOperator ((linFamDom X).prod Y) (linFamDom Y) where
  lvl _ := ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (ContinuousLinearMap.snd ℝ _ _)
  incl_comm _ _ := rfl

/-- **The ambient form of a family**: `((a, v), ξ) ↦ ((a, v), T(a) ξ)` is sc-smooth on `{a ∈ B}`. -/
lemma t4zk_amb_fam (X Y Z : ScBanach) {B : Set ℂ} (hB : IsOpen B) {T : ℂ → ScOperator Y Z}
    (hT : ∀ n, IsScFam n ℂ Y Z B T) :
    IsScSmooth (E := (linFamDom X).prod Y) (F := (linFamDom X).prod Z) (t4zkW X Y B)
      fun p => (p.1, T p.1.1 0 p.2) := by
  have hW := t4zkW_dom X Y hB
  have hfam : IsScSmooth (famDom Y B) (famMap T) := fun n => (hT n).isSck hB
  have h2 := IsScSmooth.comp hW (isScDomain_famDom hB) hfam ((t4zkFg X Y).isScSmooth hW)
    fun p hp => hp
  exact (((linFamDom X).prodFstOp Y).isScSmooth hW).scPair hW h2 |>.congr hW fun _ _ => rfl

/-- Composition of `((a, v), w) ↦ ((a, v), Γ(a) w)` with `((a, v), ξ) ↦ ((a, v), R(a, ξ))` for an
ambient map `R` sc-smooth on `{|a| < r} ⊂ ℂ ⊕ Y'`. -/
lemma t4zk_amb_comp (X Y Y' : ScBanach) {B : Set ℂ} (hB : IsOpen B) {r : ℝ}
    (hBr : ∀ a ∈ B, ‖a‖ < r) {Γ : ℂ → ScOperator Y Y'} (hΓ : ∀ n, IsScFam n ℂ Y Y' B Γ)
    {R : (linFamDom Y') 0 → Y' 0} (hR : IsScSmooth (linFamU Y' r) R) :
    IsScSmooth (E := (linFamDom X).prod Y) (F := (linFamDom X).prod Y') (t4zkW X Y B)
      fun p => (p.1, R (p.1.1, Γ p.1.1 0 p.2)) := by
  have hW := t4zkW_dom X Y hB
  have hr : IsOpen {a : ℂ | ‖a‖ < r} := isOpen_lt continuous_norm continuous_const
  have hW' := t4zkW_dom X Y' hr
  have h1 := t4zk_amb_fam X Y Y' hB hΓ
  have h2 : IsScSmooth (E := (linFamDom X).prod Y') (F := (linFamDom X).prod Y')
      (t4zkW X Y' {a | ‖a‖ < r}) fun q => (q.1, R (q.1.1, q.2)) := by
    have hc := IsScSmooth.comp hW' (isScDomain_linFamU (X := Y') (r := r)) hR
      ((t4zkFg X Y').isScSmooth hW') fun q hq => hq
    exact (((linFamDom X).prodFstOp Y').isScSmooth hW').scPair hW' hc |>.congr hW' fun _ _ => rfl
  exact IsScSmooth.comp hW hW' h2 h1 fun p hp => hBr _ hp

end Smooth

/-! ## 5. The fibre map is a local strong bundle isomorphism -/

section Iso

variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {c : T4gNode L} {E' F' : ScBanach}

variable (c) in
/-- `{x ∈ O : a ∈ B}`. -/
def t4zkV (B : Set ℂ) : Set (t4zhO L hsq c) := {x | (x : linFamDom (t4zSE L hsq c) 0).1 ∈ B}

lemma isOpen_t4zkV {B : Set ℂ} (hB : IsOpen B) : IsOpen (t4zkV (hsq := hsq) c B) :=
  hB.preimage (continuous_fst.comp continuous_subtype_val)

variable {Φ : ℂ → ScOperator (t4zfSF L hsq c) F'} {Γ : ℂ → ScOperator F' (t4zfSF L hsq c)}
  {B : Set ℂ} (hB : IsOpen B) (hBA : ∀ a ∈ B, ‖a‖ < glA0 c.hG)
  (hΦ : ∀ n, IsScFam n ℂ (t4zfSF L hsq c) F' B Φ) (hΓ : ∀ n, IsScFam n ℂ F' (t4zfSF L hsq c) B Γ)

include hB hΦ in
lemma t4zkA_smooth0 :
    (t4zhB L hsq c).toMPolyfold0.IsScSmoothOn (t4zkTB L hsq c E' F').toMPolyfold0 (t4zkA Φ)
      (t4zhP L hsq c ⁻¹' t4zkV c B) :=
  t4zk_isScSmoothOn_amb ((t4zhB L hsq c).isChart_toMChart (mem_singleton _))
    (t4zkTChart_isChart L hsq c E' F') rfl (t4zkTChart_source L hsq c E' F')
    ((isOpen_t4zkV hB).preimage (t4zhB L hsq c).continuous)
    (t4zkW_relOpen (t4zSE L hsq c) (t4zfSF L hsq c) hB)
    (t4zk_amb_fam (t4zSE L hsq c) (t4zfSF L hsq c) F' hB hΦ) (fun _ hk => hk) fun _ _ => rfl

include hB hBA hΓ in
lemma t4zkAi_smooth0 :
    (t4zkTB L hsq c E' F').toMPolyfold0.IsScSmoothOn (t4zhB L hsq c).toMPolyfold0 (t4zkAi Γ)
      (pullbackProj _ _ ⁻¹' t4zkV c B) :=
  t4zk_isScSmoothOn_amb (t4zkTChart_isChart L hsq c E' F')
    ((t4zhB L hsq c).isChart_toMChart (mem_singleton _)) (t4zkTChart_source L hsq c E' F') rfl
    ((isOpen_t4zkV hB).preimage (t4zkTB L hsq c E' F').continuous)
    (t4zkW_relOpen (t4zSE L hsq c) F' hB)
    (t4zk_amb_comp (t4zSE L hsq c) F' (t4zfSF L hsq c) hB hBA hΓ
      (saFProj_isScSmooth (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1 c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG))
    (fun _ ht => ht) fun _ _ => rfl

include hB hΦ in
lemma t4zkA_smooth1 :
    (t4zhB L hsq c).toMPolyfold1.IsScSmoothOn (t4zkTB L hsq c E' F').toMPolyfold1
      (oneRestrict _ _ (t4zkA Φ) (t4zkA_mapsTo_one Φ))
      ((t4zhP L hsq c ∘ (t4zhB L hsq c).oneVal) ⁻¹' t4zkV c B) := by
  obtain ⟨y₀, -⟩ := (t4zhB L hsq c).exists_one_over (saO0 _ _ _ _ _ _ _ _ _ _)
  obtain ⟨y₁, -⟩ := (t4zkTB L hsq c E' F').exists_one_over (saO0 _ _ _ _ _ _ _ _ _ _)
  have hc₁ := (t4zhB L hsq c).isChart_oneChart (mem_singleton _) y₀
  have hc₂ := (t4zkTB L hsq c E' F').isChart_oneChart (t4zkD_mem L hsq c E' F') y₁
  refine t4zk_isScSmoothOn_amb hc₁ hc₂ (eq_univ_of_forall fun _ => mem_univ _)
    (eq_univ_of_forall fun _ => mem_univ _)
    ((isOpen_t4zkV hB).preimage ((t4zhB L hsq c).continuous.comp
      (t4zhB L hsq c).continuous_oneVal))
    (t4zkW_relOpen (t4zSE L hsq c) (t4zfSF L hsq c).shift hB)
    (t4zk_amb_fam (t4zSE L hsq c) (t4zfSF L hsq c).shift F'.shift hB fun n => (hΦ n).shift)
    (fun _ hu => hu) fun u _ => ?_
  have hξ := (t4zk_K_mem_one (k := (t4zhB L hsq c).oneVal u)).1 ((t4zhB L hsq c).oneVal_mem u)
  exact Prod.ext rfl (t4zk_invFun_toBase (Φ _) hξ)

include hB hBA hΓ in
lemma t4zkAi_smooth1 :
    (t4zkTB L hsq c E' F').toMPolyfold1.IsScSmoothOn (t4zhB L hsq c).toMPolyfold1
      (oneRestrict _ _ (t4zkAi Γ) (t4zkAi_mapsTo_one Γ))
      ((pullbackProj _ _ ∘ (t4zkTB L hsq c E' F').oneVal) ⁻¹' t4zkV c B) := by
  obtain ⟨y₀, -⟩ := (t4zhB L hsq c).exists_one_over (saO0 _ _ _ _ _ _ _ _ _ _)
  obtain ⟨y₁, -⟩ := (t4zkTB L hsq c E' F').exists_one_over (saO0 _ _ _ _ _ _ _ _ _ _)
  have hc₁ := (t4zhB L hsq c).isChart_oneChart (mem_singleton _) y₀
  have hc₂ := (t4zkTB L hsq c E' F').isChart_oneChart (t4zkD_mem L hsq c E' F') y₁
  refine t4zk_isScSmoothOn_amb hc₂ hc₁ (eq_univ_of_forall fun _ => mem_univ _)
    (eq_univ_of_forall fun _ => mem_univ _)
    ((isOpen_t4zkV hB).preimage ((t4zkTB L hsq c E' F').continuous.comp
      (t4zkTB L hsq c E' F').continuous_oneVal))
    (t4zkW_relOpen (t4zSE L hsq c) F'.shift hB)
    (t4zk_amb_comp (t4zSE L hsq c) F'.shift (t4zfSF L hsq c).shift hB hBA (fun n => (hΓ n).shift)
      (saFProj_isScSmooth_one (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le
        nodeWeights_spec.2.1 c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG))
    (fun _ hu => hu) fun u _ => ?_
  have hw := (t4zkT_mem_one L hsq c E' F' (t := (t4zkTB L hsq c E' F').oneVal u)).1
    ((t4zkTB L hsq c E' F').oneVal_mem u)
  exact Prod.ext rfl (t4zk_invFun_toBase ((t4zkRhoOp c _).comp (Γ _)) hw)

variable (hinv1 : ∀ a ∈ B, ∀ ξ, t4zhRho L hsq c 0 a ξ = ξ → t4zhRho L hsq c 0 a (Γ a 0 (Φ a 0 ξ)) = ξ)
  (hinv2 : ∀ a ∈ B, ∀ w, Φ a 0 (t4zhRho L hsq c 0 a (Γ a 0 w)) = w)

include hinv1 in
lemma t4zkA_left {k : t4zhK L hsq c} (hk : t4zhP L hsq c k ∈ t4zkV c B) :
    t4zkAi Γ (t4zkA (E' := E') Φ k) = k :=
  Subtype.ext (Prod.ext rfl (hinv1 _ hk _ (rho_of_mem_saK _ _ _ _ _ _ _ _ _ _ k.2)))

include hinv2 in
lemma t4zkA_right {t : t4zkTK L hsq c E' F'} (ht : pullbackProj _ _ t ∈ t4zkV c B) :
    t4zkA Φ (t4zkAi Γ t) = t :=
  Subtype.ext (Prod.ext rfl (Prod.ext (t4zkT_fst L hsq c E' F' t).symm (hinv2 _ ht _)))

include hB hBA hΦ hΓ hinv1 hinv2 in
/-- **The fibre map `((a, v), ξ) ↦ ((a, v), Φ(a) ξ)` is a local strong bundle isomorphism** from
`K` to `O × F'₀` over the identity of `{x ∈ O : a ∈ B}`, on `[0]` and `[1]`. -/
theorem t4zk_A_locIso :
    MBLocIso (t4zhB L hsq c) (t4zkTB L hsq c E' F') _root_.id (t4zkA Φ) (t4zkV c B)
      (t4zkV c B) := by
  refine ⟨fun _ _ => rfl, ⟨_root_.id, MPolyfold.isScDiffeoOn_id (isOpen_t4zkV hB)⟩,
    ⟨t4zkAi Γ, ?_⟩, ⟨oneRestrict _ _ (t4zkA Φ) (t4zkA_mapsTo_one Φ),
      oneRestrict _ _ (t4zkAi Γ) (t4zkAi_mapsTo_one Γ), fun _ _ => rfl, ?_⟩⟩
  · exact
      { isScSmoothOn := t4zkA_smooth0 hB hΦ
        isScSmoothOn_inv := t4zkAi_smooth0 hB hBA hΓ
        mapsTo := fun _ hk => hk
        mapsTo_inv := fun _ ht => ht
        left_inv := fun _ hk => t4zkA_left hinv1 hk
        right_inv := fun _ ht => t4zkA_right hinv2 ht }
  · exact
      { isScSmoothOn := t4zkA_smooth1 hB hΦ
        isScSmoothOn_inv := t4zkAi_smooth1 hB hBA hΓ
        mapsTo := fun _ hk => hk
        mapsTo_inv := fun _ ht => ht
        left_inv := fun _ hu => (t4zhB L hsq c).oneVal_injective (t4zkA_left hinv1 hu)
        right_inv := fun _ hu => (t4zkTB L hsq c E' F').oneVal_injective (t4zkA_right hinv2 hu) }

end Iso

end GWMemoir
