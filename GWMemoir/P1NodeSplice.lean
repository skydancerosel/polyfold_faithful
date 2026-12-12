import GWMemoir.P1NodeSec

/-!
# The splicing on `E_{u₀}` and the retract `O` of a ghost-bubble chart of `Z_{0,3}(ℙ¹)`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.49 (p. 50), the
splicing of p. 31 and §3.1 (p. 68: the space `E_u`; Definition 3.9, p. 70: the set `O` of a good
uniformizing family), for Theorem 1.12 with genus `0`, three marked points and `Q = ℙ¹ = S²`, at
the map `u₀ = (id, e₂)` of `twoSpheres` (`GWMemoir.P1NodeSec`).

## The sc-structure of `E_{u₀}`

`P1NDense`: the smooth sections are dense in every level of `H^{3,δ₀}_c(u₀*TS²)` (Definition
1.1.6 of the book for the closed subspace `p1NFu` of the block space).  Under `P1NDense`:

* `p1NSecOf x`: the continuous section represented by a point `x`, unique by `p1n_rep_unique`;
  **`p1NEv`**: the evaluation `x ↦ η_x(σ)` at the stabilization point, a continuous linear map
  (the limit of representatives, `exists_limit_section_nodal`);
* **`p1n_isScSubspace_Eu`**: `E_{u₀} = ker ev` is an sc-subspace of the block space
  (`p1n_isScSubspace_ker`, from `p1h0_isScSubspace_ker`); `p1NEuSc`: `E_{u₀}` as an sc-Banach
  space.

## The splicing

With `P_k` the node pairs and `L_k` the reinsertions (`nodePairE`, `saIns`; the images of the
`L_k` lie in `E_{u₀}` by `p1n_saIns_mem`, when the stabilization point lies in a disc of the
atlas),

  `π_a v = v + ∑_k L_k (π_a(P_k v) - P_k v)`   (`p1NProj`),

`π_a` on the right the projection of Theorem 2.49 on the node pairs.  As for the constant map
(`GWMemoir.SaSpliceCore`): `π_a ∘ π_a = π_a` for `|a| < a₁` (`p1NProj_idem`), `π_0 = id`,
`(a, v) ↦ π_a v` is sc-smooth (`p1NProj_isScSmooth`), so

* **`p1NSplicing`**: the sc-smooth splicing `(π, E_{u₀}, {|a| < a₁})`;
* **`p1NProj_eq_self_iff`**: over `a ≠ 0` the core consists of the `v` whose node pairs have
  anti-gluing part `0`;
* **`p1NO r`**, **`p1n_isScRetract`**: the set `O = {(a, η) | |a| < a₁, π_a η = η, ‖η‖ < r}`,
  an sc-smooth retract of `ℂ ⊕ E_{u₀}`; **`p1NPoly`**: `O` as an M-polyfold.

## The hypotheses

* `P1NDense` is the statement of Definition 1.1.6 for `p1NFu`; it is a hypothesis of this file.
  It is proved in `GWMemoir.P1NDens` (`p1n_dense`, for `IsStdNeck A`, `GlueCharts A` and weights
  in `(0, 2π)`): a section along `u₀` is the sum of a part carried by the discs of the main
  sphere and the transfer `Γ ζ` of a section `ζ` along the constant map, for which the density is
  `sectionsDense_twoSpheres`.  The versions without the hypothesis are `p1NSplicingU`,
  `p1n_isScRetract_uncond` and `p1NPolyU` there.
* `P1NSigDisc A`: the stabilization point lies in a disc of `A`.  It holds when the necks of `A`
  start at `s₀ = 1` (`p1n_sigDisc_of_one`); `p1n_exists_atlas` gives such an atlas with the
  standard neck charts and gluing data.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck (IsCutoff glLength glTwist stdCutoff isCutoff_stdCutoff)

/-! ## 1. Kernels inside an sc-subspace -/

/-- **A closed subspace `B' ≤ B` cut out of an sc-subspace `B` by a continuous linear map into
a finite-dimensional space is an sc-subspace.** -/
theorem p1n_isScSubspace_ker (E : ScBanach) {B B' : Submodule ℝ (E 0)} (hB : E.IsScSubspace B)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (T : (E.ofSubspace hB) 0 →L[ℝ] F) (hcl : IsClosed (B' : Set (E 0))) (hle : B' ≤ B)
    (hT : ∀ x : (E.ofSubspace hB) 0, T x = 0 ↔ x.1 ∈ B') : E.IsScSubspace B' := by
  refine ⟨hcl, fun m x hx => ?_⟩
  have hK := p1h0_isScSubspace_ker (E.ofSubspace hB) T
  have hxB : x ∈ E.levelSub B m := hle hx
  let x' : (E.ofSubspace hB) m := ⟨x, hxB⟩
  have hx' : x' ∈ (E.ofSubspace hB).levelSub (LinearMap.ker (T : _ →ₗ[ℝ] F)) m := by
    rw [ScBanach.mem_levelSub]
    change T _ = 0
    rw [hT, ScBanach.ofSubspace_toBase_coe]
    exact hx
  have h := hK.2 m hx'
  have hmap : MapsTo (fun y : (E.ofSubspace hB) m => (y.1 : E m))
      ((((E.ofSubspace hB).levelSub (LinearMap.ker (T : _ →ₗ[ℝ] F)) m :
        Submodule ℝ ((E.ofSubspace hB) m)) : Set ((E.ofSubspace hB) m)) ∩
        (E.ofSubspace hB).smoothLvl m)
      ((E.levelSub B' m : Set (E m)) ∩ E.smoothLvl m) := by
    rintro y ⟨hy1, hy2⟩
    refine ⟨?_, E.mem_smoothLvl_iff.2 fun j => ?_⟩
    · change E.toBase m y.1 ∈ B'
      rw [← ScBanach.ofSubspace_toBase_coe hB]
      exact (hT _).1 hy1
    · obtain ⟨z, hz⟩ := (E.ofSubspace hB).mem_smoothLvl_iff.1 hy2 j
      exact ⟨z.1, by rw [← ScBanach.ofSubspace_toBase_coe hB, hz,
        ScBanach.ofSubspace_toBase_coe]⟩
  exact map_mem_closure continuous_subtype_val h hmap

/-! ## 2. The evaluation at the stabilization point and the sc-structure of `E_{u₀}` -/

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
  (hA : IsStdNeck A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **The smooth sections are dense in every level of `H^{3,δ₀}_c(u₀*TS²)`** (Definition 1.1.6
of the book). -/
def P1NDense : Prop := SectionsDense (p1NAtlas A hA) δ h0 hmono

variable (hD : P1NDense hA δ h0 hmono)

/-- `H^{3,δ₀}_c(u₀*TS²)` as an sc-Banach space. -/
abbrev p1NFuSc : ScBanach := sectionSc (p1NAtlas A hA) δ h0 hmono hD

lemma p1NFuSc_mem (x : (p1NFuSc hA δ h0 hmono hD) 0) : x.1 ∈ p1NFu hA δ h0 hmono := x.2

/-- The continuous section along `u₀` represented by `x`. -/
def p1NSecOf (x : (p1NFuSc hA δ h0 hmono hD) 0) : Section E2 twoSpheres :=
  ((mem_p1NFu_iff hA δ h0 hmono).1 (p1NFuSc_mem hA δ h0 hmono hD x)).choose

lemma p1NSecOf_spec (x : (p1NFuSc hA δ h0 hmono hD) 0) :
    IsContSection p1NFold (p1NSecOf hA δ h0 hmono hD x) ∧
      IsMatchingSection twoSpheres (p1NSecOf hA δ h0 hmono hD x) ∧
      IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono)
        (p1NSecOf hA δ h0 hmono hD x) x.1 :=
  ((mem_p1NFu_iff hA δ h0 hmono).1 (p1NFuSc_mem hA δ h0 hmono hD x)).choose_spec

lemma p1NSecOf_eq {x : (p1NFuSc hA δ h0 hmono hD) 0} {η : Section E2 twoSpheres}
    (hc : IsContSection p1NFold η)
    (hr : IsRep (A := p1NAtlas A hA) (δ := δ) (h0 := h0) (hmono := hmono) η x.1) :
    p1NSecOf hA δ h0 hmono hD x = η :=
  p1n_rep_unique δ h0 hmono contMDiff_p1NFold.continuous (p1NAtlas A hA)
    (p1NSecOf_spec hA δ h0 hmono hD x).1 (p1NSecOf_spec hA δ h0 hmono hD x).2.2 hc hr

/-- **The evaluation at the stabilization point** `σ = e₁` of the main sphere, `x ↦ η_x(σ)`. -/
def p1NEv : (p1NFuSc hA δ h0 hmono hD) 0 →L[ℝ] E2 where
  toFun x := p1NSecOf hA δ h0 hmono hD x (Sum.inl (pt 1))
  map_add' x x' := by
    have h := p1NSecOf_spec hA δ h0 hmono hD x
    have h' := p1NSecOf_spec hA δ h0 hmono hD x'
    rw [p1NSecOf_eq hA δ h0 hmono hD (x := x + x') (h.1.add h'.1) (h.2.2.add h'.2.2)]
    rfl
  map_smul' c x := by
    have h := p1NSecOf_spec hA δ h0 hmono hD x
    rw [p1NSecOf_eq hA δ h0 hmono hD (x := c • x) (h.1.smul c) (h.2.2.smul c)]
    rfl
  cont := by
    refine continuous_iff_seqContinuous.2 fun xs x hx => ?_
    have hv : Tendsto (fun n => (xs n).1) atTop (𝓝 x.1) :=
      (continuous_subtype_val.tendsto x).comp hx
    obtain ⟨η', hc', hr', hlim⟩ := exists_limit_section_nodal (p1NAtlas A hA)
      contMDiff_p1NFold.continuous hv
      (fun n => (p1NSecOf_spec hA δ h0 hmono hD (xs n)).1)
      (fun n => (p1NSecOf_spec hA δ h0 hmono hD (xs n)).2.2)
    have e := p1NSecOf_eq hA δ h0 hmono hD hc' hr'
    change Tendsto (fun n => p1NSecOf hA δ h0 hmono hD (xs n) (Sum.inl (pt 1))) atTop
      (𝓝 (p1NSecOf hA δ h0 hmono hD x (Sum.inl (pt 1))))
    rw [e]
    exact hlim _

lemma p1NEv_apply (x : (p1NFuSc hA δ h0 hmono hD) 0) :
    p1NEv hA δ h0 hmono hD x = p1NSecOf hA δ h0 hmono hD x (Sum.inl (pt 1)) := rfl

/-- `ker ev = E_{u₀}`. -/
theorem p1NEv_eq_zero_iff (x : (p1NFuSc hA δ h0 hmono hD) 0) :
    p1NEv hA δ h0 hmono hD x = 0 ↔ x.1 ∈ p1NEu hA δ h0 hmono := by
  rw [p1NEv_apply]
  refine Iff.trans ?_ (mem_p1NEu_iff hA δ h0 hmono).symm
  constructor
  · intro h
    have hs := p1NSecOf_spec hA δ h0 hmono hD x
    exact ⟨_, hs.1, hs.2.1, hs.2.2, h⟩
  · rintro ⟨η, hc, -, hr, h⟩
    rw [p1NSecOf_eq hA δ h0 hmono hD hc hr]
    exact h

include hD in
/-- **`E_{u₀}` is an sc-subspace of the block space.** -/
theorem p1n_isScSubspace_Eu : (blocks A δ h0 hmono).IsScSubspace (p1NEu hA δ h0 hmono) :=
  p1n_isScSubspace_ker (blocks A δ h0 hmono) (B := p1NFu hA δ h0 hmono) hD
    (p1NEv hA δ h0 hmono hD) (isClosed_p1NEu hA δ h0 hmono) (p1NEu_le hA δ h0 hmono)
    (p1NEv_eq_zero_iff hA δ h0 hmono hD)

/-- **`E_{u₀}` as an sc-Banach space**, with the levels `E_{u₀} ∩ (blocks)_m`. -/
abbrev p1NEuSc : ScBanach :=
  (blocks A δ h0 hmono).ofSubspace (p1n_isScSubspace_Eu hA δ h0 hmono hD)

/-! ## 3. The splicing on `E_{u₀}` -/

section Splice

variable (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **`P_k`**: the node pair, coordinate `k`, as an sc-operator `E_{u₀} → E`. -/
def p1NPairOp (k : Fin (Module.finrank ℝ E2)) : ScOperator EU (Neck.scPair δ h0 hmono) where
  lvl m := (nodePairE δ h0 hmono m k).comp
    ((blocks A δ h0 hmono).levelSub (p1NEu hA δ h0 hmono) m).subtypeL
  incl_comm m x := nodePairE_incl δ h0 hmono k m x.1

/-- **`L_k`**: the reinsertion, coordinate `k`, as an sc-operator `E → E_{u₀}`. -/
def p1NInsOp (k : Fin (Module.finrank ℝ E2)) : ScOperator (Neck.scPair δ h0 hmono) EU where
  lvl m := (saIns A δ h0 hmono (saSig_nonneg hG) m k).codRestrict
    ((blocks A δ h0 hmono).levelSub (p1NEu hA δ h0 hmono) m) fun v => by
      rw [ScBanach.mem_levelSub, toBase_saIns]
      exact p1n_saIns_mem hA δ h0 hmono hG hσ k _
  incl_comm m v := Subtype.ext (saIns_incl δ h0 hmono (saSig_nonneg hG) k m v)

local notation "PK" => p1NPairOp hA δ h0 hmono hD
local notation "LK" => p1NInsOp hA δ h0 hmono hD hG hσ

/-- **The splicing on `E_{u₀}`**: `π_a v = v + ∑_k L_k (π_a(P_k v) - P_k v)`, with
`π_a = spl249_proj a` on `E` (`π_a = id` unless `0 < |a| < 1/2`). -/
def p1NProj (a : ℂ) : EU 0 →L[ℝ] EU 0 :=
  ContinuousLinearMap.id ℝ _ + ∑ k, (LK k 0).comp
    ((Neck.spl249_proj δ h0 hmono hβ a - ContinuousLinearMap.id ℝ _).comp (PK k 0))

lemma p1NProj_apply (a : ℂ) (v : EU 0) :
    p1NProj hA δ h0 hmono hD hG hσ hβ a v =
      v + ∑ k, LK k 0 (Neck.spl249_proj δ h0 hmono hβ a (PK k 0 v) - PK k 0 v) := by
  simp only [p1NProj, add_apply, ContinuousLinearMap.id_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, sub_apply]

lemma p1NProj_val (a : ℂ) (v : EU 0) :
    (p1NProj hA δ h0 hmono hD hG hσ hβ a v).1 =
      v.1 + ∑ k, saIns A δ h0 hmono (saSig_nonneg hG) 0 k
        (Neck.spl249_proj δ h0 hmono hβ a (PK k 0 v) - PK k 0 v) := by
  rw [p1NProj_apply]
  let ι : EU 0 →L[ℝ] (blocks A δ h0 hmono) 0 :=
    ((blocks A δ h0 hmono).levelSub (p1NEu hA δ h0 hmono) 0).subtypeL
  exact (map_add ι _ _).trans (congrArg (v.1 + ·) (map_sum ι _ _))


/-- **The node pairs of `π_a v` have anti-gluing part `0`**, for `0 < |a| < a₁`. -/
theorem p1NAnti_proj {a : ℂ} (ha : a ≠ 0) (h : ‖a‖ < saA1 hG) (v : EU 0)
    (k' : Fin (Module.finrank ℝ E2)) :
    saAntiL δ h0 hmono hβ ha (saA1_half hG h)
      (PK k' 0 (p1NProj hA δ h0 hmono hD hG hσ hβ a v)) = 0 := by
  set T := saAntiL δ h0 hmono hβ ha (saA1_half hG h) with hT
  set P := Neck.spl249_proj δ h0 hmono hβ a with hP
  have hPx : ∀ z, P z = Neck.piLvl δ h0 hmono hβ (Neck.two_le_glLength ha (saA1_half hG h))
      (glTwist a) 0 z := fun z => by
    simp only [hP, Neck.spl249_proj, dif_pos (show a ≠ 0 ∧ ‖a‖ < 1 / 2 from
      ⟨ha, saA1_half hG h⟩)]
  have hR : saSig hG + 3 ≤ glLength a / 2 := saA1_len hG ha h
  have e1 : PK k' 0 (p1NProj hA δ h0 hmono hD hG hσ hβ a v) =
      PK k' 0 v + ∑ k, saN δ h0 hmono k' (saIns A δ h0 hmono (saSig_nonneg hG) 0 k
        (P (PK k 0 v) - PK k 0 v)) := by
    change saN δ h0 hmono k' (p1NProj hA δ h0 hmono hD hG hσ hβ a v).1 = _
    rw [p1NProj_val, map_add, map_sum]
    rfl
  have e2 : ∀ k, T (saN δ h0 hmono k' (saIns A δ h0 hmono (saSig_nonneg hG) 0 k
      (P (PK k 0 v) - PK k 0 v))) = if k = k' then T (P (PK k 0 v) - PK k 0 v) else 0 := by
    intro k
    by_cases hk : k = k'
    · subst hk
      rw [if_pos rfl]
      exact saAnti_saIns δ h0 hmono hβ _ _ (saSig_nonneg hG) k hR _
    · rw [if_neg hk]
      exact saAnti_saIns_other δ h0 hmono hβ _ _ (saSig_nonneg hG) k (Ne.symm hk) _
  rw [e1, map_add, map_sum]
  simp only [e2, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← map_add, add_sub_cancel, hPx]
  exact Neck.antiGlue_piLvl δ h0 hmono hβ _ _ 0 _

/-- **`π_a v = v` when the node pairs of `v` have anti-gluing part `0`.** -/
theorem p1NProj_of_anti {a : ℂ} (ha : a ≠ 0) (h2 : ‖a‖ < 1 / 2) (v : EU 0)
    (hv : ∀ k, saAntiL δ h0 hmono hβ ha h2 (PK k 0 v) = 0) :
    p1NProj hA δ h0 hmono hD hG hσ hβ a v = v := by
  rw [p1NProj_apply]
  have hk : ∀ k, Neck.spl249_proj δ h0 hmono hβ a (PK k 0 v) - PK k 0 v = 0 := fun k => by
    rw [sub_eq_zero]
    simp only [Neck.spl249_proj, dif_pos (show a ≠ 0 ∧ ‖a‖ < 1 / 2 from ⟨ha, h2⟩)]
    exact (Neck.piLvl_eq_self_iff δ h0 hmono hβ _ _ 0 _).2 (hv k)
  simp only [hk, map_zero, Finset.sum_const_zero, add_zero]

/-- `π_0 = id`. -/
theorem p1NProj_zero (v : EU 0) : p1NProj hA δ h0 hmono hD hG hσ hβ 0 v = v := by
  rw [p1NProj_apply]
  have hk : ∀ k, Neck.spl249_proj δ h0 hmono hβ 0 (PK k 0 v) - PK k 0 v = 0 := fun k => by
    simp [Neck.spl249_proj]
  simp only [hk, map_zero, Finset.sum_const_zero, add_zero]

/-- **`π_a ∘ π_a = π_a`** for `|a| < a₁`. -/
theorem p1NProj_idem {a : ℂ} (h : ‖a‖ < saA1 hG) :
    (p1NProj hA δ h0 hmono hD hG hσ hβ a).comp
      (p1NProj hA δ h0 hmono hD hG hσ hβ a) =
      p1NProj hA δ h0 hmono hD hG hσ hβ a := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [ContinuousLinearMap.comp_apply]
  by_cases ha : a = 0
  · subst ha; rw [p1NProj_zero]
  · exact p1NProj_of_anti hA δ h0 hmono hD hG hσ hβ ha (saA1_half hG h) _
      fun k => p1NAnti_proj hA δ h0 hmono hD hG hσ hβ ha h v k

/-- **The points of the core over `a ≠ 0`**: `π_a v = v` exactly when the node pairs of `v` have
anti-gluing part `0`, i.e. `π_a` is the identity on them. -/
theorem p1NProj_eq_self_iff {a : ℂ} (ha : a ≠ 0) (h : ‖a‖ < saA1 hG) (v : EU 0) :
    p1NProj hA δ h0 hmono hD hG hσ hβ a v = v ↔
      ∀ k, saAntiL δ h0 hmono hβ ha (saA1_half hG h) (PK k 0 v) = 0 := by
  constructor
  · intro hv k
    rw [← hv]
    exact p1NAnti_proj hA δ h0 hmono hD hG hσ hβ ha h v k
  · exact p1NProj_of_anti hA δ h0 hmono hD hG hσ hβ ha (saA1_half hG h) v


/-! ## 4. The sc-smooth splicing and the retract `O` -/

/-- The parameter disk `{|a| < a₁}`. -/
def p1NBall : Set ((ScBanach.const ℂ) 0) := {a | ‖a‖ < saA1 hG}

lemma p1NBall_relOpen : IsRelOpenInQuadrant (ScBanach.const ℂ) univ (p1NBall hG) :=
  ⟨isPartialQuadrant_univ _, p1NBall hG, isOpen_lt continuous_norm continuous_const,
    (inter_univ _).symm⟩

lemma p1NBall_prod : (p1NBall hG) ×ˢ (univ : Set (EU 0)) = linFamU EU (saA1 hG) := by
  ext p; simp [p1NBall, linFamU]

include hδ0 in
/-- **`(a, v) ↦ π_a v` is sc-smooth** on `{|a| < a₁} ⊂ ℂ ⊕ E_{u₀}`: it is
`v + ∑_k L_k (π_a(P_k v) - P_k v)` with `P_k`, `L_k` sc-operators and `(a, x) ↦ π_a x`
sc-smooth on `B_{1/2} ⊕ E` (`memoir_theorem_2_49_two`). -/
theorem p1NProj_isScSmooth :
    IsScSmooth (linFamU EU (saA1 hG)) fun p : (linFamDom EU) 0 =>
      p1NProj hA δ h0 hmono hD hG hσ hβ p.1 p.2 := by
  have hT := Neck.memoir_theorem_2_49_two δ h0 hmono hβ hδ0
  unfold Neck.MemoirTheorem249Two at hT
  have hU : IsScDomain (linFamDom EU) (linFamU EU (saA1 hG)) := isScDomain_linFamU
  have hV : IsScDomain ((ScBanach.const ℂ).prod (Neck.scPair δ h0 hmono))
      {p | ‖p.1‖ < 1 / 2} := isScDomain_linFamU
  have hk : ∀ k, IsScSmooth (linFamU EU (saA1 hG)) fun p : (linFamDom EU) 0 =>
      LK k 0 (Neck.piSc δ h0 hmono hβ (p.1, PK k 0 p.2) - PK k 0 p.2) := fun k => by
    have hP : IsScSmooth (linFamU EU (saA1 hG)) fun p : (linFamDom EU) 0 => PK k 0 p.2 :=
      ((PK k).comp ((ScBanach.const ℂ).prodSndOp EU)).isScSmooth hU
    have hfst : IsScSmooth (linFamU EU (saA1 hG)) fun p : (linFamDom EU) 0 => p.1 :=
      ((ScBanach.const ℂ).prodFstOp EU).isScSmooth hU
    have hpi := hT.comp hU hV (hfst.scPair hU hP) fun p hp => saA1_half hG hp
    have hsub := hpi.sub hU hP
    exact ((LK k).isScSmooth (isScDomain_univ _)).comp hU (isScDomain_univ _) hsub
      (mapsTo_univ _ _)
  have hid : IsScSmooth (linFamU EU (saA1 hG)) fun p : (linFamDom EU) 0 => p.2 :=
    ((ScBanach.const ℂ).prodSndOp EU).isScSmooth hU
  refine (hid.add hU (IsScSmooth.finsetSum hU Finset.univ fun k _ => hk k)).congr hU
    fun p _ => ?_
  rw [p1NProj_apply]
  simp only [Neck.spl249_proj_apply]

/-- **Theorem 2.49 on `E_{u₀}`**: the splicing `S = (π, E_{u₀}, {|a| < a₁})`. -/
def p1NSplicing : ScSplicing (ScBanach.const ℂ) EU univ where
  V := p1NBall hG
  proj := p1NProj hA δ h0 hmono hD hG hσ hβ
  relOpen := p1NBall_relOpen hG
  idem a ha := p1NProj_idem hA δ h0 hmono hD hG hσ hβ ha
  isScSmooth := by
    rw [p1NBall_prod]
    exact p1NProj_isScSmooth hA δ h0 hmono hD hG hσ hδ0 hβ


/-- **The splicing core is an sc-smooth retract** of `ℂ ⊕ E_{u₀}`, `π_0 = id`, and over
`0 < |a| < a₁` the core consists of the `v` whose node pairs have anti-gluing part `0`. -/
theorem p1n_theorem_2_49 :
    0 < saA1 hG ∧
    IsScRetract ((ScBanach.const ℂ).prod EU) (univ ×ˢ univ)
      (p1NSplicing hA δ h0 hmono hD hG hσ hδ0 hβ).core ∧
    (∀ v, p1NProj hA δ h0 hmono hD hG hσ hβ 0 v = v) ∧
    ∀ (a : ℂ) (v : EU 0) (ha : a ≠ 0) (h : ‖a‖ < saA1 hG),
      ((a, v) ∈ (p1NSplicing hA δ h0 hmono hD hG hσ hδ0 hβ).core ↔
        ∀ k, saAntiL δ h0 hmono hβ ha (saA1_half hG h) (PK k 0 v) = 0) := by
  refine ⟨saA1_pos hG, (p1NSplicing hA δ h0 hmono hD hG hσ hδ0 hβ).isScRetract_core,
    p1NProj_zero hA δ h0 hmono hD hG hσ hβ, fun a v ha h => ?_⟩
  change (‖a‖ < saA1 hG ∧ p1NProj hA δ h0 hmono hD hG hσ hβ a v = v) ↔ _
  rw [and_iff_right h]
  exact p1NProj_eq_self_iff hA δ h0 hmono hD hG hσ hβ ha h v

/-- **The set `O`** of the chart: `{(a, η) ∈ ℂ ⊕ E_{u₀} | |a| < a₁, π_a η = η, ‖η‖ < r}`. -/
def p1NO (r : ℝ) : Set (((ScBanach.const ℂ).prod EU) 0) :=
  (p1NSplicing hA δ h0 hmono hD hG hσ hδ0 hβ).core ∩ {x | ‖x.2‖ < r}

/-- **`O` is an sc-smooth retract** (Proposition 2.3.1 (1)): an open subset of the splicing
core. -/
theorem p1n_isScRetract (r : ℝ) :
    IsScRetract ((ScBanach.const ℂ).prod EU) (univ ×ˢ univ)
      (p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r) :=
  proposition_2_3_1_one (p1NSplicing hA δ h0 hmono hD hG hσ hδ0 hβ).isScRetract_core
    (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)

lemma mem_p1NO {r : ℝ} {x : ((ScBanach.const ℂ).prod EU) 0} :
    x ∈ p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r ↔
      ‖x.1‖ < saA1 hG ∧ p1NProj hA δ h0 hmono hD hG hσ hβ x.1 x.2 = x.2 ∧ ‖x.2‖ < r :=
  and_assoc

/-- The centre `(0, 0)` of `O`. -/
def p1NO0 {r : ℝ} (hr : 0 < r) : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r :=
  ⟨(0, 0), (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).2
    ⟨by simpa using saA1_pos hG, map_zero _, by simpa using hr⟩⟩

/-- **`O` as an M-polyfold**: the sc-smooth retract with its single chart, on `ULift O`. -/
abbrev p1NPoly {r : ℝ} (hr : 0 < r) :
    MPolyfold (ULift.{1} (p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r)) :=
  saUPolyR (p1n_isScRetract hA δ h0 hmono hD hG hσ hδ0 hβ r)
    (p1NO0 hA δ h0 hmono hD hG hσ hδ0 hβ hr)

end Splice

end GWMemoir
