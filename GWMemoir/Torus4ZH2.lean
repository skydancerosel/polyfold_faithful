import GWMemoir.Torus4ZH1

/-!
# The translation of the strong bundles `K → O` between two nodal charts on one common atlas

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.3 (Theorem 3.13) and
§3.6 (Proposition 3.39), for two nodal charts at `q₁`, `q₂` moved from one datum `c₀`
(`GWMemoir.Torus4GlobZ1`).

The base transition is the translation `τ_e(a, v) = (a, v + e)` (`t4zTau`,
`GWMemoir.Torus4GlobZ2`).  The fibres of the strong bundles `K → O` of the two charts
(`saBundle`, `GWMemoir.SaFredBundle`) are one closed subspace of one block space, and `ρ_a` is
one map of the blocks (`t4zh_rho_comm`).  So the map
`((a, v), ξ) ↦ ((a, v + e), ξ)` is a local strong bundle isomorphism over `τ_e`.

* `t4zhG`, `t4zhU`: the base map `ι ∘ τ_e ∘ ι⁻¹` on `{x ∈ O : ‖v‖ < r_{q₁}, ‖v + e‖ < r_{q₂}}`;
  `t4zh_G_diffeo`, `t4zh_G_val`.
* `t4zhTr`: the bundle map; `t4zh_Tr_val`: over `t4zhU` it is `((a, v), ξ) ↦ ((a, v + e), ξ)`.
* **`t4zh_Tr_locIso`**: `t4zhTr` is a local strong bundle isomorphism (`MBLocIso`) on `[0]` and
  `[1]`, with inverse the translation by `-e`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle
open Neck (isCutoff_stdCutoff)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

section Tr

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)

/-- The strong bundle `K → O` of the nodal chart with data `c`. -/
abbrev t4zhB (c : T4gNode L) :=
  saBundle (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
    c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG

/-- The base `O` of `K → O`. -/
abbrev t4zhO (c : T4gNode L) :=
  saO (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
    c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG

/-- The total space `K`. -/
abbrev t4zhK (c : T4gNode L) :=
  saK (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
    c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG

/-- The projection `K → O`. -/
abbrev t4zhP (c : T4gNode L) :=
  saP (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
    c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG

/-- The inclusion `O_q → O`. -/
abbrev t4zhι (c : T4gNode L) :=
  t4nbι c.q (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
    c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG

/-- Its inverse on `{‖v‖ < r_q}`. -/
abbrev t4zhS (c : T4gNode L) :=
  t4zhσ c.q (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
    c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG

/-- The image `{x ∈ O : ‖v‖ < r_q}` of `O_q`. -/
abbrev t4zhRc (c : T4gNode L) :=
  t4zhR c.q (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
    c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG

variable (c₀ : T4gNode L) (q₁ q₂ : TorusQ L) (e : E)

/-! ## 1. The base map -/

/-- **The base map** `ι ∘ τ_e ∘ ι⁻¹ : O(q₁) → O(q₂)`. -/
def t4zhG : t4zhO L hsq (c₀.t4zMove L q₁) → t4zhO L hsq (c₀.t4zMove L q₂) :=
  t4zhι L hsq (c₀.t4zMove L q₂) ∘ (t4zTau L hsq c₀ q₁ q₂ e ∘ t4zhS L hsq (c₀.t4zMove L q₁))

/-- **Its domain**: `{x ∈ O : ‖v‖ < r_{q₁}, ‖v + e‖ < r_{q₂}}`. -/
def t4zhU : Set (t4zhO L hsq (c₀.t4zMove L q₁)) :=
  t4zhRc L hsq (c₀.t4zMove L q₁) ∩ t4zhS L hsq (c₀.t4zMove L q₁) ⁻¹' t4zDom L hsq c₀ q₁ q₂ e

/-- The M-polyfold `O`. -/
abbrev t4zhBase (c : T4gNode L) :=
  saBase (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
    c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG

/-- The M-polyfold `O_q`. -/
abbrev t4zhQP (c : T4gNode L) :=
  saQPoly c.q (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG isCutoff_stdCutoff

/-- `ι : t4zDom e → t4zhU e` is an sc-diffeomorphism. -/
lemma t4zh_ιV_diffeo :
    (t4zhQP L hsq (c₀.t4zMove L q₁)).IsScDiffeoOn (t4zhBase L hsq (c₀.t4zMove L q₁))
      (t4zhι L hsq (c₀.t4zMove L q₁)) (t4zhS L hsq (c₀.t4zMove L q₁)) (t4zDom L hsq c₀ q₁ q₂ e)
      (t4zhU L hsq c₀ q₁ q₂ e) :=
  (t4zh_ι_diffeo _ _ _ _ _ _ _ _ _ _ _).restrict (isOpen_t4zDom L hsq c₀ q₁ q₂ e) (subset_univ _)

/-- **The base map is an sc-diffeomorphism** `t4zhU e → t4zhU (-e)`, with inverse the base map
of `-e`. -/
theorem t4zh_G_diffeo :
    (t4zhBase L hsq (c₀.t4zMove L q₁)).IsScDiffeoOn (t4zhBase L hsq (c₀.t4zMove L q₂))
      (t4zhG L hsq c₀ q₁ q₂ e) (t4zhG L hsq c₀ q₂ q₁ (-e)) (t4zhU L hsq c₀ q₁ q₂ e)
      (t4zhU L hsq c₀ q₂ q₁ (-e)) :=
  (t4zh_ιV_diffeo L hsq c₀ q₂ q₁ (-e)).comp
    ((t4zTau_isScDiffeoOn e).comp (t4zh_ιV_diffeo L hsq c₀ q₁ q₂ e).symm)

lemma isOpen_t4zhU : IsOpen (t4zhU L hsq c₀ q₁ q₂ e) :=
  (t4zh_G_diffeo L hsq c₀ q₁ q₂ e).isOpen_source

variable {L hsq c₀ q₁ q₂ e}

/-- **The base map is the translation** on its domain. -/
lemma t4zh_G_val {x : t4zhO L hsq (c₀.t4zMove L q₁)} (hx : x ∈ t4zhU L hsq c₀ q₁ q₂ e) :
    (t4zhG L hsq c₀ q₁ q₂ e x : linFamDom (t4zSE L hsq (c₀.t4zMove L q₂)) 0) =
      t4zFt L hsq c₀ q₁ q₂ e x := by
  have h1 := t4zhσ_val _ _ _ _ _ _ _ _ _ _ _ (t4zhR_mem _ _ _ _ _ _ _ _ _ _ _ hx.1)
  change (t4zTau L hsq c₀ q₁ q₂ e (t4zhS L hsq (c₀.t4zMove L q₁) x)).down.1 = _
  rw [t4zTau_of_mem hx.2, h1]

/-! ## 2. The bundle map -/

variable (L hsq c₀ q₁ q₂ e)

lemma t4zhTr_mem (k : t4zhK L hsq (c₀.t4zMove L q₁)) :
    (((t4zhG L hsq c₀ q₁ q₂ e (t4zhP L hsq (c₀.t4zMove L q₁) k) :
        linFamDom (t4zSE L hsq (c₀.t4zMove L q₂)) 0),
      t4zhRho L hsq (c₀.t4zMove L q₂) 0
        (t4zhG L hsq c₀ q₁ q₂ e (t4zhP L hsq (c₀.t4zMove L q₁) k) :
          linFamDom (t4zSE L hsq (c₀.t4zMove L q₂)) 0).1
        (t4zhFOp L hsq c₀ q₁ q₂ 0 (k : linFamDom (t4zSE L hsq (c₀.t4zMove L q₁)) 0 ×
          t4zfSF L hsq (c₀.t4zMove L q₁) 0).2)) ∈ t4zhK L hsq (c₀.t4zMove L q₂)) :=
  mk_mem_saK _ _ _ _ _ _ _ _ _ _ (t4zhG L hsq c₀ q₁ q₂ e _).2 (saFLvl_idem _ _ _ _ _ _ _ _ _ _ _ _ _)

/-- **The bundle map** `((a, v), ξ) ↦ (g(a, v), ρ_{a'} ξ)`, `g` the base map. -/
def t4zhTr (k : t4zhK L hsq (c₀.t4zMove L q₁)) : t4zhK L hsq (c₀.t4zMove L q₂) :=
  ⟨_, t4zhTr_mem L hsq c₀ q₁ q₂ e k⟩

lemma t4zhTr_covers (k : t4zhK L hsq (c₀.t4zMove L q₁)) :
    t4zhP L hsq (c₀.t4zMove L q₂) (t4zhTr L hsq c₀ q₁ q₂ e k) =
      t4zhG L hsq c₀ q₁ q₂ e (t4zhP L hsq (c₀.t4zMove L q₁) k) := rfl

variable {L hsq c₀ q₁ q₂ e}

/-- **Over `t4zhU` the bundle map is `((a, v), ξ) ↦ ((a, v + e), ξ)`.** -/
lemma t4zh_Tr_val {k : t4zhK L hsq (c₀.t4zMove L q₁)}
    (hk : t4zhP L hsq (c₀.t4zMove L q₁) k ∈ t4zhU L hsq c₀ q₁ q₂ e) :
    (t4zhTr L hsq c₀ q₁ q₂ e k : linFamDom (t4zSE L hsq (c₀.t4zMove L q₂)) 0 ×
        t4zfSF L hsq (c₀.t4zMove L q₂) 0) =
      (t4zFt L hsq c₀ q₁ q₂ e (k : linFamDom (t4zSE L hsq (c₀.t4zMove L q₁)) 0 ×
          t4zfSF L hsq (c₀.t4zMove L q₁) 0).1,
        t4zhFOp L hsq c₀ q₁ q₂ 0 (k : linFamDom (t4zSE L hsq (c₀.t4zMove L q₁)) 0 ×
          t4zfSF L hsq (c₀.t4zMove L q₁) 0).2) := by
  have hg := t4zh_G_val hk
  refine Prod.ext hg ?_
  change t4zhRho L hsq (c₀.t4zMove L q₂) 0 (t4zhG L hsq c₀ q₁ q₂ e _ :
    linFamDom (t4zSE L hsq (c₀.t4zMove L q₂)) 0).1 _ = _
  rw [hg]
  change t4zhRho L hsq (c₀.t4zMove L q₂) 0 (k.1.1.1) _ = _
  rw [← t4zh_rho_comm]
  exact congrArg _ (rho_of_mem_saK _ _ _ _ _ _ _ _ _ _ k.2)

end Tr

/-! ## 3. The bundle map is a local strong bundle isomorphism -/

section Iso

variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {c₀ : T4gNode L} {q₁ q₂ : TorusQ L} {e : E}

lemma t4zh_Tr_left {k : t4zhK L hsq (c₀.t4zMove L q₁)}
    (hk : t4zhP L hsq (c₀.t4zMove L q₁) k ∈ t4zhU L hsq c₀ q₁ q₂ e) :
    t4zhTr L hsq c₀ q₂ q₁ (-e) (t4zhTr L hsq c₀ q₁ q₂ e k) = k := by
  have hk' : t4zhP L hsq (c₀.t4zMove L q₂) (t4zhTr L hsq c₀ q₁ q₂ e k) ∈
      t4zhU L hsq c₀ q₂ q₁ (-e) := (t4zh_G_diffeo L hsq c₀ q₁ q₂ e).mapsTo hk
  apply Subtype.ext
  rw [t4zh_Tr_val hk', t4zh_Tr_val hk]
  exact Prod.ext (t4zFt_neg L hsq c₀ q₁ q₂ e _) (t4zhFOp_inv L hsq c₀ q₁ q₂ 0 _)

lemma t4zh_Tr_right {k : t4zhK L hsq (c₀.t4zMove L q₂)}
    (hk : t4zhP L hsq (c₀.t4zMove L q₂) k ∈ t4zhU L hsq c₀ q₂ q₁ (-e)) :
    t4zhTr L hsq c₀ q₁ q₂ e (t4zhTr L hsq c₀ q₂ q₁ (-e) k) = k := by
  have h := t4zh_Tr_left (e := -e) hk
  rwa [neg_neg] at h

variable (L hsq c₀ q₁ q₂ e)

/-- The ambient translation `((a, v), ξ) ↦ ((a, v + e), ξ)` on `(ℂ ⊕ H^{3,δ₀}_c) ⊕ H^{2,δ₀}`. -/
lemma t4zh_amb0 :
    IsScSmooth (E := (linFamDom (t4zSE L hsq (c₀.t4zMove L q₁))).prod
        (t4zfSF L hsq (c₀.t4zMove L q₁)))
      (F := (linFamDom (t4zSE L hsq (c₀.t4zMove L q₂))).prod (t4zfSF L hsq (c₀.t4zMove L q₂)))
      univ (Prod.map (t4zFt L hsq c₀ q₁ q₂ e) (t4zhFOp L hsq c₀ q₁ q₂ 0)) := by
  have h := IsScSmooth.prodMap (isScDomain_univ _) (isScDomain_univ _)
    (by rw [univ_prod_univ]; exact isScDomain_univ _) (t4zFt_isScSmooth L hsq c₀ q₁ q₂ e)
    ((t4zhFOp L hsq c₀ q₁ q₂).isScSmooth (isScDomain_univ _))
  rwa [univ_prod_univ] at h

/-- The ambient translation on `(ℂ ⊕ H^{3,δ₀}_c) ⊕ H^{2,δ₀}¹`, level `[1]` of the fibre. -/
lemma t4zh_amb1 :
    IsScSmooth (E := (linFamDom (t4zSE L hsq (c₀.t4zMove L q₁))).prod
        (t4zfSF L hsq (c₀.t4zMove L q₁)).shift)
      (F := (linFamDom (t4zSE L hsq (c₀.t4zMove L q₂))).prod
        (t4zfSF L hsq (c₀.t4zMove L q₂)).shift)
      univ (Prod.map (t4zFt L hsq c₀ q₁ q₂ e) ((t4zhFOp L hsq c₀ q₁ q₂).shift 0)) := by
  have h := IsScSmooth.prodMap (isScDomain_univ _) (isScDomain_univ _)
    (by rw [univ_prod_univ]; exact isScDomain_univ _) (t4zFt_isScSmooth L hsq c₀ q₁ q₂ e)
    ((t4zhFOp L hsq c₀ q₁ q₂).shift.isScSmooth (isScDomain_univ _))
  rwa [univ_prod_univ] at h

/-- The bundle map on `[0]`, as an sc-smooth map over `t4zhU`. -/
lemma t4zh_Tr_smooth0 :
    (t4zhB L hsq (c₀.t4zMove L q₁)).toMPolyfold0.IsScSmoothOn
      (t4zhB L hsq (c₀.t4zMove L q₂)).toMPolyfold0 (t4zhTr L hsq c₀ q₁ q₂ e)
      (t4zhP L hsq (c₀.t4zMove L q₁) ⁻¹' t4zhU L hsq c₀ q₁ q₂ e) :=
  t4zh_isScSmoothOn_amb ((t4zhB L hsq (c₀.t4zMove L q₁)).isChart_toMChart (mem_singleton _))
    ((t4zhB L hsq (c₀.t4zMove L q₂)).isChart_toMChart (mem_singleton _)) rfl rfl
    ((isOpen_t4zhU L hsq c₀ q₁ q₂ e).preimage (t4zhB L hsq (c₀.t4zMove L q₁)).continuous)
    (t4zh_amb0 L hsq c₀ q₁ q₂ e) fun _ hk => t4zh_Tr_val hk

/-- **On `[0]` the bundle map is an sc-diffeomorphism** over `t4zhU`. -/
theorem t4zh_Tr_zero :
    (t4zhB L hsq (c₀.t4zMove L q₁)).toMPolyfold0.IsScDiffeoOn
      (t4zhB L hsq (c₀.t4zMove L q₂)).toMPolyfold0 (t4zhTr L hsq c₀ q₁ q₂ e)
      (t4zhTr L hsq c₀ q₂ q₁ (-e)) (t4zhP L hsq (c₀.t4zMove L q₁) ⁻¹' t4zhU L hsq c₀ q₁ q₂ e)
      (t4zhP L hsq (c₀.t4zMove L q₂) ⁻¹' t4zhU L hsq c₀ q₂ q₁ (-e)) where
  isScSmoothOn := t4zh_Tr_smooth0 L hsq c₀ q₁ q₂ e
  isScSmoothOn_inv := t4zh_Tr_smooth0 L hsq c₀ q₂ q₁ (-e)
  mapsTo _ hk := (t4zh_G_diffeo L hsq c₀ q₁ q₂ e).mapsTo hk
  mapsTo_inv _ hk := (t4zh_G_diffeo L hsq c₀ q₁ q₂ e).mapsTo_inv hk
  left_inv _ hk := t4zh_Tr_left hk
  right_inv _ hk := t4zh_Tr_right hk

/-- The bundle map preserves `K[1]`: `ρ_a` and the identity of the blocks preserve level `1`. -/
lemma t4zh_Tr_one :
    MapsTo (t4zhTr L hsq c₀ q₁ q₂ e) (t4zhB L hsq (c₀.t4zMove L q₁)).oneSet
      (t4zhB L hsq (c₀.t4zMove L q₂)).oneSet := by
  intro k hk
  rw [(t4zhB L hsq (c₀.t4zMove L q₁)).mem_oneSet_iff (mem_singleton _) (mem_univ _)] at hk
  rw [(t4zhB L hsq (c₀.t4zMove L q₂)).mem_oneSet_iff (mem_singleton _) (mem_univ _)]
  obtain ⟨w, hw⟩ := hk
  refine ⟨t4zhRho L hsq (c₀.t4zMove L q₂) 1
    (t4zhG L hsq c₀ q₁ q₂ e (t4zhP L hsq (c₀.t4zMove L q₁) k) :
      linFamDom (t4zSE L hsq (c₀.t4zMove L q₂)) 0).1 (t4zhFOp L hsq c₀ q₁ q₂ 1 w), ?_⟩
  refine (toBase_saFLvl _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
  refine congrArg _ (((t4zhFOp L hsq c₀ q₁ q₂).toBase_comm 1 w).trans ?_)
  exact congrArg _ hw

/-- The bundle map on `[1]`. -/
abbrev t4zhTr1 :=
  oneRestrict (t4zhB L hsq (c₀.t4zMove L q₁)) (t4zhB L hsq (c₀.t4zMove L q₂))
    (t4zhTr L hsq c₀ q₁ q₂ e) (t4zh_Tr_one L hsq c₀ q₁ q₂ e)

/-- The bundle map on `[1]`, as an sc-smooth map over `t4zhU`: in the charts `Φ[1]` it is the
ambient translation on `(ℂ ⊕ H^{3,δ₀}_c) ⊕ H^{2,δ₀}¹`. -/
lemma t4zh_Tr_smooth1 :
    (t4zhB L hsq (c₀.t4zMove L q₁)).toMPolyfold1.IsScSmoothOn
      (t4zhB L hsq (c₀.t4zMove L q₂)).toMPolyfold1 (t4zhTr1 L hsq c₀ q₁ q₂ e)
      ((t4zhP L hsq (c₀.t4zMove L q₁) ∘ (t4zhB L hsq (c₀.t4zMove L q₁)).oneVal) ⁻¹'
        t4zhU L hsq c₀ q₁ q₂ e) := by
  obtain ⟨y₀, -⟩ := (t4zhB L hsq (c₀.t4zMove L q₁)).exists_one_over
    (saO0 _ _ _ _ _ _ _ _ _ _)
  obtain ⟨y₁, -⟩ := (t4zhB L hsq (c₀.t4zMove L q₂)).exists_one_over
    (saO0 _ _ _ _ _ _ _ _ _ _)
  have hc₁ := (t4zhB L hsq (c₀.t4zMove L q₁)).isChart_oneChart (mem_singleton _) y₀
  have hc₂ := (t4zhB L hsq (c₀.t4zMove L q₂)).isChart_oneChart (mem_singleton _) y₁
  refine t4zh_isScSmoothOn_amb hc₁ hc₂ (eq_univ_of_forall fun _ => mem_univ _)
    (eq_univ_of_forall fun _ => mem_univ _)
    ((isOpen_t4zhU L hsq c₀ q₁ q₂ e).preimage ((t4zhB L hsq (c₀.t4zMove L q₁)).continuous.comp
      (t4zhB L hsq (c₀.t4zMove L q₁)).continuous_oneVal))
    (t4zh_amb1 L hsq c₀ q₁ q₂ e) fun u hu => ?_
  have h1 := ((t4zhB L hsq (c₀.t4zMove L q₁)).mem_oneSet_iff (mem_singleton _)
    (mem_univ _)).1 ((t4zhB L hsq (c₀.t4zMove L q₁)).oneVal_mem u)
  change ((t4zhTr L hsq c₀ q₁ q₂ e _ : linFamDom (t4zSE L hsq (c₀.t4zMove L q₂)) 0 ×
      t4zfSF L hsq (c₀.t4zMove L q₂) 0).1, Function.invFun ((t4zfSF L hsq (c₀.t4zMove L q₂)).toBase 1)
      (t4zhTr L hsq c₀ q₁ q₂ e _ : linFamDom (t4zSE L hsq (c₀.t4zMove L q₂)) 0 ×
        t4zfSF L hsq (c₀.t4zMove L q₂) 0).2) = (t4zFt L hsq c₀ q₁ q₂ e _, t4zhFOp L hsq c₀ q₁ q₂ 1
      (Function.invFun ((t4zfSF L hsq (c₀.t4zMove L q₁)).toBase 1) _))
  rw [t4zh_Tr_val hu]
  refine Prod.ext rfl ?_
  change Function.invFun ((t4zfSF L hsq (c₀.t4zMove L q₂)).toBase 1) (t4zhFOp L hsq c₀ q₁ q₂ 0
    ((t4zhB L hsq (c₀.t4zMove L q₁)).oneVal u : linFamDom (t4zSE L hsq (c₀.t4zMove L q₁)) 0 ×
      t4zfSF L hsq (c₀.t4zMove L q₁) 0).2) = _
  have hw : (t4zfSF L hsq (c₀.t4zMove L q₁)).toBase 1
      (Function.invFun ((t4zfSF L hsq (c₀.t4zMove L q₁)).toBase 1)
        ((t4zhB L hsq (c₀.t4zMove L q₁)).oneVal u : linFamDom (t4zSE L hsq (c₀.t4zMove L q₁)) 0 ×
          t4zfSF L hsq (c₀.t4zMove L q₁) 0).2) =
      ((t4zhB L hsq (c₀.t4zMove L q₁)).oneVal u : linFamDom (t4zSE L hsq (c₀.t4zMove L q₁)) 0 ×
          t4zfSF L hsq (c₀.t4zMove L q₁) 0).2 := Function.invFun_eq h1
  have h2 : t4zhFOp L hsq c₀ q₁ q₂ 0
      ((t4zhB L hsq (c₀.t4zMove L q₁)).oneVal u : linFamDom (t4zSE L hsq (c₀.t4zMove L q₁)) 0 ×
        t4zfSF L hsq (c₀.t4zMove L q₁) 0).2 =
      (t4zfSF L hsq (c₀.t4zMove L q₂)).toBase 1 (t4zhFOp L hsq c₀ q₁ q₂ 1
        (Function.invFun ((t4zfSF L hsq (c₀.t4zMove L q₁)).toBase 1)
          ((t4zhB L hsq (c₀.t4zMove L q₁)).oneVal u :
            linFamDom (t4zSE L hsq (c₀.t4zMove L q₁)) 0 × t4zfSF L hsq (c₀.t4zMove L q₁) 0).2)) :=
    (congrArg _ hw.symm).trans ((t4zhFOp L hsq c₀ q₁ q₂).toBase_comm 1 _).symm
  rw [h2]
  exact Function.leftInverse_invFun ((t4zfSF L hsq (c₀.t4zMove L q₂)).toBase_injective 1) _

/-- **The translation of the strong bundles is a local strong bundle isomorphism** over the base
map `t4zhG` from `t4zhU e` onto `t4zhU (-e)`, on `[0]` and `[1]`. -/
theorem t4zh_Tr_locIso :
    MBLocIso (t4zhB L hsq (c₀.t4zMove L q₁)) (t4zhB L hsq (c₀.t4zMove L q₂))
      (t4zhG L hsq c₀ q₁ q₂ e) (t4zhTr L hsq c₀ q₁ q₂ e) (t4zhU L hsq c₀ q₁ q₂ e)
      (t4zhU L hsq c₀ q₂ q₁ (-e)) where
  covers _ _ := rfl
  base := ⟨_, t4zh_G_diffeo L hsq c₀ q₁ q₂ e⟩
  zero := ⟨_, t4zh_Tr_zero L hsq c₀ q₁ q₂ e⟩
  one := by
    refine ⟨t4zhTr1 L hsq c₀ q₁ q₂ e, t4zhTr1 L hsq c₀ q₂ q₁ (-e), fun _ _ => rfl,
      t4zh_Tr_smooth1 L hsq c₀ q₁ q₂ e, t4zh_Tr_smooth1 L hsq c₀ q₂ q₁ (-e),
      fun _ hu => (t4zh_G_diffeo L hsq c₀ q₁ q₂ e).mapsTo hu,
      fun _ hu => (t4zh_G_diffeo L hsq c₀ q₁ q₂ e).mapsTo_inv hu, fun u hu => ?_, fun u hu => ?_⟩
    · exact (t4zhB L hsq (c₀.t4zMove L q₁)).oneVal_injective (t4zh_Tr_left hu)
    · exact (t4zhB L hsq (c₀.t4zMove L q₂)).oneVal_injective (t4zh_Tr_right hu)

end Iso

end GWMemoir
