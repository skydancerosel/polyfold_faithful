import GWMemoir.G1WA2
import Polyfold.Examples.Classical.Structure
import Polyfold.Chapter8.TangentEp

/-!
# The ep-groupoid of `P(4,6)`: effectivity, (ZHOU), the orbit space

For Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 7.2.1,
7.4.5 and 7.5.1.

## What is formalized (namespace `GWMemoir`)

* `g1wDg a b`: the linear map `(z, w) ↦ (a z, b w)` of `ℝ⁴ = ℂ²`;
* `g1wIsoSheet`: an isotropy element `(p, i, λ)` lies on the global sheet `y ↦ ((i, y), i, λ)`, on
  which the target is the linear map `(z, w) ↦ (λ^(d (1 - i)) z, conj λ · w)`;
* `isZhou_of_linear_sheets`: (ZHOU) for an ep-groupoid all of whose non-trivial isotropy elements
  lie on such a sheet and move a tangent vector;
* `isEffective_g1wX`, `trivialSubgroup_g1wX`, `isZhou_g1wX`: the element `λ ≠ 1` moves every
  `w ≠ 0`;
* `hasParacompactOrbitSpace_g1wX`, `degIndex_g1wPObj`, `isTame_g1wPObj`.
-/

open Set Function Topology Polyfold Polyfold.MPolyfold Filter

open scoped ContDiff ComplexConjugate

noncomputable section

namespace GWMemoir

open Polyfold.Examples.Classical (baseTangent levelVal_tangentProj_baseTangent
  tangentChartMap_baseTangent)

/-! ### Diagonal linear maps -/

/-- `(z, w) ↦ (a z, b w)` on `ℝ⁴ = ℂ × ℂ`. -/
def g1wDg (a b : ℂ) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  (g1wCE.symm : (ℂ × ℂ) →L[ℝ] (Fin 4 → ℝ)).comp
    ((((ContinuousLinearMap.mul ℝ ℂ a).comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).prod
      ((ContinuousLinearMap.mul ℝ ℂ b).comp (ContinuousLinearMap.snd ℝ ℂ ℂ))).comp
        (g1wCE : (Fin 4 → ℝ) →L[ℝ] ℂ × ℂ))

theorem g1wDg_apply (a b : ℂ) (x : Fin 4 → ℝ) :
    g1wDg a b x = g1wMk (a * g1wFst x) (b * g1wSnd x) := rfl

@[simp] theorem g1wFst_dg (a b : ℂ) (x : Fin 4 → ℝ) : g1wFst (g1wDg a b x) = a * g1wFst x := rfl

@[simp] theorem g1wSnd_dg (a b : ℂ) (x : Fin 4 → ℝ) : g1wSnd (g1wDg a b x) = b * g1wSnd x := rfl

/-- Two points of `ℝ⁴` agree iff both complex coordinates do. -/
theorem g1w_ext4 {x y : Fin 4 → ℝ} (h1 : g1wFst x = g1wFst y) (h2 : g1wSnd x = g1wSnd y) :
    x = y := g1wCE.injective (Prod.ext h1 h2)

theorem g1wDg_one (x : Fin 4 → ℝ) : g1wDg 1 1 x = x :=
  g1w_ext4 (one_mul _) (one_mul _)

theorem g1wDg_mul (a b a' b' : ℂ) (x : Fin 4 → ℝ) :
    g1wDg (a * a') (b * b') x = g1wDg a b (g1wDg a' b' x) :=
  g1w_ext4 (mul_assoc _ _ _) (mul_assoc _ _ _)

/-! ### The sheet of an isotropy element -/

/-- For `λ^(d i) = 1` the morphisms `((i, y), i, λ)`, `y ∈ ℝ⁴`. -/
def g1wIsoSheet (i : Fin 2) (l : ℂ) (hl : l ^ g1wd i = 1) (y : Fin 4 → ℝ) : G1wMor :=
  ⟨(⟨i, y⟩, i, l), by rw [G1wRel, hl, one_mul]; exact g1wSl_self ⟨i, y⟩⟩

theorem g1wSrc_isoSheet (i : Fin 2) (l : ℂ) (hl : l ^ g1wd i = 1) (y : Fin 4 → ℝ) :
    g1wSrc (g1wIsoSheet i l hl y) = ⟨i, y⟩ := rfl

/-- On the sheet of an isotropy element the target is linear. -/
theorem g1wTgt_isoSheet (i : Fin 2) (l : ℂ) (hl : l ^ g1wd i = 1) (y : Fin 4 → ℝ) :
    g1wTgt (g1wIsoSheet i l hl y) = ⟨i, g1wDg (l ^ g1wd (1 - i)) (conj l) y⟩ := by
  have h : g1wSl ⟨i, y⟩ (1 - i) = g1wFst y := g1wSl_of_ne (p := ⟨i, y⟩) (g1w_one_sub_ne i)
  change (⟨i, g1wMk (l ^ g1wd (1 - i) * g1wSl ⟨i, y⟩ (1 - i)) (conj l * g1wSnd y)⟩ : G1wObj) = _
  rw [h]
  rfl

theorem continuous_g1wIsoSheet (i : Fin 2) (l : ℂ) (hl : l ^ g1wd i = 1) :
    Continuous (g1wIsoSheet i l hl) := by
  rw [← continuousOn_univ]
  have h : Continuous fun y : Fin 4 → ℝ => (⟨i, y⟩ : G1wObj) :=
    continuous_sigmaMk (σ := fun _ : Fin 2 => Fin 4 → ℝ)
  exact continuousOn_into_g1wMor h.continuousOn continuousOn_const
    continuousOn_const

theorem isScSmoothMap_g1wIsoSheet (i : Fin 2) (l : ℂ) (hl : l ^ g1wd i = 1) :
    (rnPolyfold 4).IsScSmoothMap g1wPMor (g1wIsoSheet i l hl) :=
  isScSmoothOn_into_g1wPMor.2 ⟨(continuous_g1wIsoSheet i l hl).continuousOn,
    isScSmoothMap_sigmaMk (fun _ : Fin 2 => rnPolyfold 4) i⟩

theorem g1w_isotropy_pow {p : G1wObj} (g : g1wX.Isotropy p) : g1wL g.val ^ g1wd p.1 = 1 := by
  have h := g.val.2
  have h1 : g.val.1.1 = p := g.src_val
  have h2 : g.val.1.2.1 = p.1 := g1wJ_isotropy g
  rw [G1wRel, h1, h2, g1wSl_self, mul_one] at h
  exact h

/-- An isotropy element lies on its sheet. -/
theorem g1w_isotropy_eq_sheet {p : G1wObj} (g : g1wX.Isotropy p) :
    g.val = g1wIsoSheet p.1 (g1wL g.val) (g1w_isotropy_pow g) p.2 :=
  g1wMor_ext g.src_val (g1wJ_isotropy g) rfl

theorem g1w_isotropy_ne_one {p : G1wObj} {g : g1wX.Isotropy p} (hg : g ≠ 1) :
    conj (g1wL g.val) ≠ 1 := fun h =>
  hg ((g1w_isotropy_eq_one_iff g).2 (by rw [← Complex.conj_conj (g1wL g.val), h, map_one]))

/-! ### Effectivity -/

/-- **`g1wX` is effective** (Definition 7.2.1): near an isotropy element with `λ ≠ 1` there are
morphisms with the same `λ` and `w ≠ 0`, and `conj λ · w ≠ w`. -/
theorem isEffective_g1wX : g1wX.IsEffective := by
  intro p g hg W hW hgW
  set l := g1wL g.val
  have hl := g1w_isotropy_pow g
  have hc : Continuous fun t : ℂ => g1wIsoSheet p.1 l hl (g1wMk (g1wZ p) t) :=
    (continuous_g1wIsoSheet _ _ _).comp
      (continuous_g1wMk.comp (continuous_const.prodMk continuous_id))
  have hmem : g1wW p ∈ (fun t : ℂ => g1wIsoSheet p.1 l hl (g1wMk (g1wZ p) t)) ⁻¹' W := by
    change g1wIsoSheet p.1 l hl (g1wMk (g1wFst p.2) (g1wSnd p.2)) ∈ W
    rw [g1wMk_eta, ← g1w_isotropy_eq_sheet g]
    exact hgW
  obtain ⟨t, ht, ht0⟩ := (dense_compl_singleton (0 : ℂ)).inter_open_nonempty _
    (hW.preimage hc) ⟨_, hmem⟩
  refine ⟨_, ht, fun h => ?_⟩
  have h1 : g1wW (g1wIsoSheet p.1 l hl (g1wMk (g1wZ p) t)).1.1 = _ := congrArg g1wW h
  have h2 : t = conj l * t := h1
  have h3 : (conj l - 1) * t = 0 := by linear_combination -h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact g1w_isotropy_ne_one hg (sub_eq_zero.1 h4)
  · exact ht0 h4

/-- Every `T_p` is trivial. -/
theorem trivialSubgroup_g1wX (p : G1wObj) : g1wX.trivialSubgroup p = ⊥ :=
  g1wX.isEffective_iff_trivialSubgroup_eq_bot.1 isEffective_g1wX p

/-! ### (ZHOU) -/

/-- Equal maps have equal tangent maps. -/
theorem g1w_tangentMap_congr {A B : Type*} [TopologicalSpace A] [T2Space A] [ParacompactSpace A]
    [TopologicalSpace B] [T2Space B] [ParacompactSpace B] {PA : MPolyfold A} {PB : MPolyfold B}
    {f f' : A → B} (e : f = f') (h : PA.IsScSmoothMap PB f) (h' : PA.IsScSmoothMap PB f') :
    MPolyfold.tangentMap h = MPolyfold.tangentMap h' := by
  subst e; rfl

/-- `T L` sends `(x₀, u)` to `(x₀, L u)` for a linear `L` with `L x₀ = x₀`. -/
theorem tangentMap_baseTangent {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) {x₀ : Fin n → ℝ}
    (hL : L x₀ = x₀) (h : (rnPolyfold n).IsScSmoothMap (rnPolyfold n) L) (u : Fin n → ℝ) :
    tangentChartMap (isChart_rnChart x₀) (MPolyfold.tangentMap h (baseTangent x₀ u)) =
      ((0 : Fin n → ℝ), L u) := by
  rw [tangentChartMap_tangentMap_of_linear h (isChart_rnChart x₀) (isChart_rnChart x₀)
    (ScOperator.ofConst L) (fun _ _ => mem_univ _) (fun y _ => ?_) (mem_univ _),
    tangentChartMap_baseTangent]
  · refine Prod.ext ?_ rfl
    change L (0 : Fin n → ℝ) = 0
    exact map_zero _
  · change L y - x₀ = L (y - x₀)
    rw [map_sub, hL]

/-- **(ZHOU) from linear sheets.**  Suppose that every isotropy element `g ≠ 1` of a smooth object
lies on a sheet parametrized by `ℝⁿ`, `g = σ(x₀)`, with `s ∘ σ = F` and `t ∘ σ = F ∘ L` for an
sc-smooth `F : ℝⁿ → X` with an sc-smooth left inverse and a linear `L ≠ 1`.  Then (ZHOU) holds
(2021 Definition 7.4.5, p. 331). -/
theorem isZhou_of_linear_sheets {Obj Mor : Type} [TopologicalSpace Obj] [T2Space Obj]
    [ParacompactSpace Obj] [TopologicalSpace Mor] [T2Space Mor] [ParacompactSpace Mor]
    (X : EpGroupoid Obj Mor) (n : ℕ)
    (H : ∀ x ∈ X.PObj.smoothSet, ∀ g : X.Isotropy x, g ≠ 1 →
      ∃ (F : (Fin n → ℝ) → Obj) (σ : (Fin n → ℝ) → Mor) (ρ : Obj → (Fin n → ℝ))
        (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (x₀ u : Fin n → ℝ),
        (rnPolyfold n).IsScSmoothMap X.PObj F ∧ (rnPolyfold n).IsScSmoothMap X.PMor σ ∧
        X.PObj.IsScSmoothMap (rnPolyfold n) ρ ∧ (∀ y, X.src (σ y) = F y) ∧
        (∀ y, X.tgt (σ y) = F (L y)) ∧ (∀ y, ρ (F y) = y) ∧ σ x₀ = g.val ∧ L u ≠ u) :
    X.IsZhou := by
  intro y g hg
  by_contra hne
  have hg1 : g ≠ 1 := fun h => hne (by rw [h]; exact Subgroup.one_mem _)
  obtain ⟨F, σ, ρ, L, x₀, u, hF, hσ, hρ, hs, ht, hρF, hσ0, hu⟩ :=
    H _ (X.PObj.smoothVal_mem y) g hg1
  have hLs : (rnPolyfold n).IsScSmoothMap (rnPolyfold n) L := isScSmoothMap_rn_of_contDiff
    L.contDiff
  have hFx : F x₀ = X.PObj.smoothVal y := by rw [← hs, hσ0]; exact g.src_val
  have hLx : L x₀ = x₀ := by
    rw [← hρF (L x₀), ← ht, hσ0, show X.tgt g.val = _ from g.tgt_val, ← hFx, hρF]
  set b := baseTangent x₀ u with hb
  have hbv : (rnPolyfold n).levelVal 1 ((rnPolyfold n).tangentProj b) = x₀ :=
    levelVal_tangentProj_baseTangent x₀ u
  -- `Ts(Tσ b) = TF b` and `Tt(Tσ b) = TF(TL b)`
  have e1 : MPolyfold.tangentMap X.isScSmoothMap_src (MPolyfold.tangentMap hσ b) =
      MPolyfold.tangentMap hF b := by
    have h := congrFun (MPolyfold.tangentMap_comp X.isScSmoothMap_src hσ) b
    rw [← Function.comp_apply (f := MPolyfold.tangentMap X.isScSmoothMap_src), ← h]
    exact congrFun (g1w_tangentMap_congr (funext hs) _ _) b
  have e2 : MPolyfold.tangentMap X.isScSmoothMap_tgt (MPolyfold.tangentMap hσ b) =
      MPolyfold.tangentMap hF (MPolyfold.tangentMap hLs b) := by
    have h := congrFun (MPolyfold.tangentMap_comp X.isScSmoothMap_tgt hσ) b
    have h' := congrFun (MPolyfold.tangentMap_comp hF hLs) b
    rw [← Function.comp_apply (f := MPolyfold.tangentMap X.isScSmoothMap_tgt), ← h,
      ← Function.comp_apply (f := MPolyfold.tangentMap hF), ← h']
    exact congrFun (g1w_tangentMap_congr (funext ht) _ _) b
  have hfib : MPolyfold.tangentMap hF b ∈
      X.PObj.tangentFiber (X.PObj.smoothIncl y 1) := by
    change X.PObj.tangentProj _ = _
    refine level_ext ?_
    rw [levelVal_tangentProj_tangentMap, hbv]
    exact hFx
  have e3 := hg _ hfib
  have hbase : X.tBase (MPolyfold.tangentMap hσ b) = g.val := by
    change X.PMor.levelVal 1 (X.PMor.tangentProj _) = _
    rw [levelVal_tangentProj_tangentMap, hbv, hσ0]
  have e4 : X.tangentMor g.val (MPolyfold.tangentMap hF b) =
      MPolyfold.tangentMap hF (MPolyfold.tangentMap hLs b) := by
    rw [← e1, ← e2, ← hbase]
    exact X.tangentMor_tSrc _
  rw [e4] at e3
  have hid : ∀ v, MPolyfold.tangentMap hρ (MPolyfold.tangentMap hF v) = v := fun v => by
    have h := congrFun (MPolyfold.tangentMap_comp hρ hF) v
    rw [← Function.comp_apply (f := MPolyfold.tangentMap hρ), ← h]
    have h2 := congrFun (MPolyfold.tangentMap_id (P := rnPolyfold n)) v
    exact (congrFun (g1w_tangentMap_congr (funext hρF) _ _) v).trans h2
  have e5 := congrArg (MPolyfold.tangentMap hρ) e3
  rw [hid, hid] at e5
  have e6 := congrArg (tangentChartMap (isChart_rnChart x₀)) e5
  rw [tangentMap_baseTangent L hLx, tangentChartMap_baseTangent] at e6
  exact hu (congrArg Prod.snd e6)

/-- The coordinates `(i, x) ↦ x` are sc-smooth. -/
theorem isScSmoothMap_g1w_snd :
    g1wPObj.IsScSmoothMap (rnPolyfold 4) fun p : G1wObj => p.2 :=
  (isScSmoothMap_sigma_iff _).2 fun _ => isScSmoothMap_id

/-- `λ ≠ 1` moves the vector `(0, 1)`. -/
theorem g1wDg_ne {a b : ℂ} (hb : b ≠ 1) : g1wDg a b (g1wMk 0 1) ≠ g1wMk 0 1 := fun h => by
  have h1 : b * 1 = 1 := congrArg g1wSnd h
  exact hb (by rwa [mul_one] at h1)

/-- **(ZHOU) for `g1wX`** (2021 Definition 7.4.5, p. 331): `λ ≠ 1` moves the tangent vectors in
the direction of `w`. -/
theorem isZhou_g1wX : g1wX.IsZhou :=
  isZhou_of_linear_sheets g1wX 4 fun p _ g hg =>
    ⟨fun y => (⟨p.1, y⟩ : G1wObj), g1wIsoSheet p.1 _ (g1w_isotropy_pow g), fun q => q.2, _, p.2,
      g1wMk 0 1,
      isScSmoothMap_sigmaMk (fun _ : Fin 2 => rnPolyfold 4) p.1, isScSmoothMap_g1wIsoSheet _ _ _,
      isScSmoothMap_g1w_snd, fun _ => rfl, g1wTgt_isoSheet _ _ _, fun _ => rfl,
      (g1w_isotropy_eq_sheet g).symm, g1wDg_ne (g1w_isotropy_ne_one hg)⟩

/-! ### The orbit space, the boundary -/

instance : SecondCountableTopology G1wObj := inferInstance

/-- **The orbit space is paracompact** (Definition 7.5.1). -/
theorem hasParacompactOrbitSpace_g1wX : g1wX.HasParacompactOrbitSpace := g1wX.remark_7_5_2

/-- The degeneracy index vanishes. -/
theorem degIndex_g1wPObj (p : G1wObj) : g1wPObj.degIndex p = 0 := by
  obtain ⟨i, x⟩ := p
  rw [degIndex_sigma]
  exact MPolyfold.degIndex_rn x

/-- The object space is tame. -/
theorem isTame_g1wPObj : g1wPObj.IsTame := (isTame_sigma_iff _).2 fun _ => rnPolyfold_isTame

end GWMemoir
