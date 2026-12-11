import GWMemoir.ConstraintIndex
import GWMemoir.NcAnyLocProps
import GWMemoir.S2EtaProps
import GWMemoir.NcMapShift

/-!
# Restriction to a finite-codimension sc-subspace and product with a finite-dimensional factor

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7 (p. 102),
4.8 (p. 104), 4.23 (p. 118) and 4.25 (p. 121), in memoir form (`GWMemoir.FilledSection`, `A = 0`,
`H` the whole space), and the index count of Theorem 4.6 (p. 101) for a chart of the form
`V × H₀`, `V` finite-dimensional and `H₀` an sc-subspace of finite codimension of the section
space.  Linear algebra: HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 1.1.9
and Proposition 1.1.10.

For sc-Banach spaces `E`, `F`, a finite-dimensional `V` and an sc-subspace `H ⊆ E` with
`dim E₀/H < ∞`, the sc-operator

  `P : V ⊕ H → E`,   `(c, x) ↦ x`   (`p1cP V hH`)

has kernel `V × 0` and range `H`, so its index is `dim V − dim E₀/H` (`p1cP_linIndex`).

## Fredholm operators

* `p1c_isClosed_map`: a Fredholm operator maps closed subspaces to closed subspaces;
* `p1c_isFredholm_comp`: for `T` Fredholm and `P` of finite index with closed range, `T ∘ P` is
  Fredholm of index `ind P + ind T`;
* **`p1c_isScFredholm`**: for `T` sc-Fredholm, `T ∘ P` is sc-Fredholm of index
  `ind T + dim V − dim E₀/H`.

## Maps with `C^∞` level maps

`P1cLvl f U n` collects, for `f : E₀ → F₀` and `U ⊆ E₀`: `f` maps `E_m` into `F_m` with `C^∞`
level maps, `f` is regularizing on `U`, and the linearization at every smooth point of `U` is
sc-Fredholm of index `n`.

* **`P1cLvl.props`**: on an open `U ∋ 0` this gives Propositions 4.7, 4.23 (index `n`), 4.25
  and 4.8 for `f` on `U`;
* **`P1cLvl.comp`**: `f ∘ P` on `P⁻¹(U)`, index `n + dim V − dim E₀/H`;
* **`P1cLvl.shift`**: the translate `x ↦ f(x + p)` by a smooth point `p` (the section in the
  chart centred at `p`) on `U − p`, index `n`;
* `P1cLvl.mono`: restriction to a smaller set;
* `p1c_derivOpAt_comp`: the linearization of `f ∘ P` is `Df(P x) ∘ P`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped ContDiff

noncomputable section

namespace GWMemoir

open Polyfold

/-! ## 1. Fredholm operators and compositions -/

section Fred

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **A Fredholm operator maps closed subspaces to closed subspaces**: `T` is open onto its
closed range, whose kernel is finite-dimensional (`isClosed_map_of_surjective`). -/
theorem p1c_isClosed_map {T : E →L[ℝ] F} (hT : T.IsFredholm) {M : Submodule ℝ E}
    (hM : IsClosed (M : Set E)) :
    IsClosed ((M.map (T : E →ₗ[ℝ] F) : Submodule ℝ F) : Set F) := by
  set R := LinearMap.range (T : E →ₗ[ℝ] F)
  have hR : IsClosed (R : Set F) := hT.isClosed_range
  have : CompleteSpace R := hR.completeSpace_coe
  set T' : E →L[ℝ] R := T.codRestrict R (fun x => LinearMap.mem_range_self _ x)
  have hs : Surjective T' := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  have hker : LinearMap.ker (T' : E →ₗ[ℝ] R) = LinearMap.ker (T : E →ₗ[ℝ] F) := by
    ext x
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have : FiniteDimensional ℝ (LinearMap.ker (T' : E →ₗ[ℝ] R)) := by
    rw [hker]; exact hT.finite_ker
  have h := isClosed_map_of_surjective T' hs M hM
  have e : ((M.map (T : E →ₗ[ℝ] F) : Submodule ℝ F) : Set F) =
      Subtype.val '' ((M.map (T' : E →ₗ[ℝ] R) : Submodule ℝ R) : Set R) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨T' x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [e]
  exact hR.isClosedMap_subtype_val _ h

/-- **`T ∘ P` is Fredholm of index `ind P + ind T`** for `T` Fredholm and `P` of finite index
with closed range. -/
theorem p1c_isFredholm_comp {T : E →L[ℝ] F} (hT : T.IsFredholm) {P : X →L[ℝ] E}
    (hP : HasFiniteIndex (P : X →ₗ[ℝ] E))
    (hPc : IsClosed ((LinearMap.range (P : X →ₗ[ℝ] E) : Submodule ℝ E) : Set E)) :
    (T.comp P).IsFredholm ∧
      fredholmIndex (T.comp P) = linIndex (P : X →ₗ[ℝ] E) + fredholmIndex T := by
  have hTf := Polyfold.IsFredholm.hasFiniteIndex hT
  have hfin := hP.comp hTf
  have hind := linIndex_comp hP hTf
  refine ⟨isFredholm_of_banach _ hfin.finite_ker ?_ hfin.finite_coker, hind⟩
  change IsClosed ((LinearMap.range ((T : E →ₗ[ℝ] F) ∘ₗ (P : X →ₗ[ℝ] E)) :
    Submodule ℝ F) : Set F)
  rw [LinearMap.range_comp]
  exact p1c_isClosed_map hT hPc

end Fred

/-! ## 2. The sc-operator `(c, x) ↦ x` on `V ⊕ H` -/

section ScP

variable {E F : ScBanach} (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {H : Submodule ℝ (E 0)} (hH : E.IsScSubspace H)

/-- `V ⊕ H` with the constant sc-structure on `V` and the induced one on `H`. -/
abbrev p1cX : ScBanach := (ScBanach.const V).prod (E.ofSubspace hH)

/-- **The sc-operator `P : V ⊕ H → E`, `(c, x) ↦ x`.** -/
def p1cP : ScOperator (p1cX V hH) E where
  lvl m := (E.levelSub H m).subtypeL.comp
    (ContinuousLinearMap.snd ℝ V (E.levelSub H m))
  incl_comm _ _ := rfl

lemma p1cX_toBase (m : ℕ) (x : (p1cX V hH) m) :
    (p1cX V hH).toBase m x = (x.1, (E.ofSubspace hH).toBase m x.2) := by
  rw [ScBanach.prod_toBase, ScBanach.const_toBase]

/-- A point of `V ⊕ H` lies on level `m` iff its `H`-component lies on level `m` of `E`. -/
lemma p1c_mem_range_toBase {m : ℕ} {e : (p1cX V hH) 0} :
    e ∈ range ((p1cX V hH).toBase m) ↔ p1cP V hH 0 e ∈ range (E.toBase m) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨p1cP V hH m y, (p1cP V hH).toBase_comm m y⟩
  · intro h
    have h' : e.2 ∈ range ((E.ofSubspace hH).toBase m) :=
      (ScBanach.ofSubspace_mem_range_toBase_iff hH).2 h
    obtain ⟨y, hy⟩ := h'
    refine ⟨(show (p1cX V hH) m from (e.1, y)), ?_⟩
    rw [p1cX_toBase, hy]

/-- The kernel of `P₀` is `V × 0`. -/
def p1cPKerEquiv : LinearMap.ker (p1cP V hH 0 : (p1cX V hH) 0 →ₗ[ℝ] E 0) ≃ₗ[ℝ] V where
  toFun p := p.1.1
  invFun c := ⟨(c, 0), rfl⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv p := by
    refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    exact (p.2 : p1cP V hH 0 p.1 = 0).symm
  right_inv _ := rfl

/-- The range of `P₀` is `H`. -/
lemma p1cP_range : LinearMap.range (p1cP V hH 0 : (p1cX V hH) 0 →ₗ[ℝ] E 0) = H := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact y.2.2
  · intro hx
    exact ⟨((0 : V), (⟨x, hx⟩ : (E.ofSubspace hH) 0)), rfl⟩

variable [FiniteDimensional ℝ (E 0 ⧸ H)]

lemma p1cP_hasFiniteIndex :
    HasFiniteIndex (p1cP V hH 0 : (p1cX V hH) 0 →ₗ[ℝ] E 0) := by
  refine ⟨(p1cPKerEquiv V hH).symm.finiteDimensional, ?_⟩
  rw [p1cP_range]
  infer_instance

/-- **The index of `P₀` is `dim V − dim E₀/H`.** -/
lemma p1cP_linIndex : linIndex (p1cP V hH 0 : (p1cX V hH) 0 →ₗ[ℝ] E 0) =
    (finrank ℝ V : ℤ) - finrank ℝ (E 0 ⧸ H) := by
  unfold linIndex
  rw [(p1cPKerEquiv V hH).finrank_eq, p1cP_range]

/-- **`T ∘ P` is sc-Fredholm of index `ind T + dim V − dim E₀/H`** for `T` sc-Fredholm
(through `isScFredholm_iff`: Fredholm on level `0` and regularizing). -/
theorem p1c_isScFredholm {T : ScOperator E F} (hT : IsScFredholm T) :
    IsScFredholm (T.comp (p1cP V hH)) ∧
      scIndex (T.comp (p1cP V hH)) =
        scIndex T + finrank ℝ V - finrank ℝ (E 0 ⧸ H) := by
  obtain ⟨hF, hreg⟩ := isScFredholm_iff.1 hT
  have hPc : IsClosed ((LinearMap.range (p1cP V hH 0 : (p1cX V hH) 0 →ₗ[ℝ] E 0) :
      Submodule ℝ (E 0)) : Set (E 0)) := by
    rw [p1cP_range]; exact hH.isClosed
  obtain ⟨h1, h2⟩ := p1c_isFredholm_comp hF (p1cP_hasFiniteIndex V hH) hPc
  refine ⟨isScFredholm_iff.2 ⟨h1, fun m e he => ?_⟩, ?_⟩
  · exact (p1c_mem_range_toBase V hH).2 (hreg m _ he)
  · change fredholmIndex ((T 0).comp (p1cP V hH 0)) = fredholmIndex (T 0) + _ - _
    rw [h2, p1cP_linIndex]
    ring

end ScP

/-! ## 3. Maps with `C^∞` level maps -/

section Lvl

variable {E F : ScBanach}

/-- **`f` has `C^∞` level maps, is regularizing on `U`, and its linearization at every smooth
point of `U` is sc-Fredholm of index `n`.** -/
structure P1cLvl (f : E 0 → F 0) (U : Set (E 0)) (n : ℤ) : Prop where
  mem : ∀ m (x : E m), f (E.toBase m x) ∈ range (F.toBase m)
  cd : ∀ m, ContDiff ℝ ∞ (levelMap f m)
  reg : ∀ m (x : E m), E.toBase m x ∈ U → f (E.toBase m x) ∈ range (F.toBase (m + 1)) →
    E.toBase m x ∈ range (E.toBase (m + 1))
  fred : ∀ (x : E 1) (hs : x ∈ E.smoothLvl 1), E.toBase 1 x ∈ U →
    IsScFredholm (derivOpAt (ncMap_isScSmooth_of mem cd)
        (show x ∈ E.lvlSet univ 1 from mem_univ _) hs) ∧
      scIndex (derivOpAt (ncMap_isScSmooth_of mem cd)
        (show x ∈ E.lvlSet univ 1 from mem_univ _) hs) = n

variable {f : E 0 → F 0} {U : Set (E 0)} {n : ℤ}

/-- Restriction to a smaller set. -/
theorem P1cLvl.mono (h : P1cLvl f U n) {W : Set (E 0)} (hW : W ⊆ U) : P1cLvl f W n :=
  ⟨h.mem, h.cd, fun m x hx => h.reg m x (hW hx), fun x hs hx => h.fred x hs (hW hx)⟩

/-- The sc-derivative on `E₀` is the derivative of `f` at the base point. -/
lemma p1c_scDeriv_eq (hmem : ∀ m (x : E m), f (E.toBase m x) ∈ range (F.toBase m))
    (hcd : ∀ m, ContDiff ℝ ∞ (levelMap f m)) (x : E 1) :
    scDeriv univ f x = fderiv ℝ f (E.toBase 1 x) := by
  have h := ncMap_levelDeriv_of hmem hcd 0 x
  rw [levelDeriv_zero, funext (levelMap_zero f)] at h
  exact h

lemma p1c_differentiable (hcd : ∀ m, ContDiff ℝ ∞ (levelMap f m)) : Differentiable ℝ f := by
  have h := (hcd 0).differentiable (by simp)
  rwa [funext (levelMap_zero f)] at h

/-- **Propositions 4.7, 4.23, 4.25 and 4.8 on an open `U ∋ 0`** (`A = 0`, `H = E₀`), with
index `n` at every smooth point of `U`. -/
theorem P1cLvl.props (h : P1cLvl f U n) (hU : IsOpen U) (h0 : (0 : E 0) ∈ U) :
    ∃ hgs : IsScSmooth U f, Prop_4_7 U f ∧ Prop_4_23 U f ⊥ ⊤ hgs ∧ Prop_4_25 U f ⊥ ⊤ ∧
      Prop_4_8 U f ∧
      ∀ (x : E 1) (hx : x ∈ E.lvlSet U 1) (hs : x ∈ E.smoothLvl 1),
        IsScFredholm (derivOpAt hgs hx hs) ∧ scIndex (derivOpAt hgs hx hs) = n := by
  have hgs : IsScSmooth U f := ncLoc_isScSmooth h.mem h.cd hU
  have hF : ∀ (x : E 1) (hx : x ∈ E.lvlSet U 1) (hs : x ∈ E.smoothLvl 1),
      IsScFredholm (derivOpAt hgs hx hs) ∧ scIndex (derivOpAt hgs hx hs) = n := by
    intro x hx hs
    rw [ncLoc_derivOpAt h.mem h.cd hU hgs (ncMap_isScSmooth_of h.mem h.cd) hx (mem_univ _) hs]
    exact h.fred x hs hx
  have h425u : Prop_4_25 univ f ⊥ ⊤ := by
    have h' := ncMap_prop_4_25_shift E.smooth.zero_mem h.mem h.cd
    have e : ncMap_shift f 0 = f := funext fun x => by simp only [ncMap_shift, add_zero]
    rwa [e] at h'
  have h425 : Prop_4_25 U f ⊥ ⊤ := ncLoc_prop_4_25 h.mem h.cd hU h425u
  have hFl : ∀ (m : ℕ) (p₀ : E m), E.toBase m p₀ ∈ U → E.toBase m p₀ ∈ E.smooth →
      (fderiv ℝ (levelMap f m) p₀).IsFredholm := by
    intro m p₀ hp hsm
    obtain ⟨x, hx1⟩ := (E.mem_smooth_iff.1 hsm) 1
    have hx : x ∈ E.lvlSet U 1 := by
      rw [ScBanach.mem_lvlSet, hx1]; exact hp
    have hs : x ∈ E.smoothLvl 1 := by
      change E.toBase 1 x ∈ (E.smooth : Set (E 0))
      rw [hx1]; exact hsm
    rw [ncLoc_fderiv_levelMap h.mem h.cd hU hgs hx hs m hx1.symm]
    obtain ⟨s⟩ := (hF x hx hs).1
    exact s.isFredholm m
  have h423 : Prop_4_23 U f ⊥ ⊤ hgs :=
    ⟨⟨fun x hx hs => (hF x hx hs).1,
      fun x hx hs x' hx' hs' => by rw [(hF x hx hs).2, (hF x' hx' hs').2]⟩,
      ncLoc_prop_4_23_2 h.cd, ncLoc_prop_4_23_3_of h.mem h.cd hU hFl⟩
  exact ⟨hgs, ⟨hgs, fun m x hx hfx => h.reg m x hx hfx⟩, h423, h425,
    ncLoc_prop_4_8 hU h0 hgs h423 h425, hF⟩

/-- **The translate by a smooth point**: `x ↦ f(x + p)` on `U − p`, with the same index. -/
theorem P1cLvl.shift (h : P1cLvl f U n) {p : E 0} (hp : p ∈ E.smooth) :
    P1cLvl (ncMap_shift f p) ((· + p) ⁻¹' U) n := by
  refine ⟨ncMap_mem_shift hp h.mem, ncMap_contDiff_shift hp h.mem h.cd, fun m x hx hfx => ?_,
    fun x hs hx => ?_⟩
  · have e : ncMap_shift f p (E.toBase m x) = f (E.toBase m (x + ncMap_lift hp m)) := by
      rw [map_add, ncMap_toBase_lift]; rfl
    rw [e] at hfx
    have hx' : E.toBase m (x + ncMap_lift hp m) ∈ U := by
      rw [map_add, ncMap_toBase_lift]; exact hx
    obtain ⟨y, hy⟩ := h.reg m _ hx' hfx
    refine ⟨y - ncMap_lift hp (m + 1), ?_⟩
    rw [map_sub, hy, map_add, ncMap_toBase_lift, ncMap_toBase_lift, add_sub_cancel_right]
  · rw [ncMap_derivOpAt_shift hp h.mem h.cd (ncMap_isScSmooth_of h.mem h.cd)]
    refine h.fred _ _ ?_
    rw [map_add, ncMap_toBase_lift]
    exact hx

end Lvl

/-! ## 4. Composition with `P` -/

section Comp

variable {E F : ScBanach} (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {H : Submodule ℝ (E 0)} (hH : E.IsScSubspace H)
  {f : E 0 → F 0}

lemma p1c_mem_comp (hmem : ∀ m (x : E m), f (E.toBase m x) ∈ range (F.toBase m)) (m : ℕ)
    (x : (p1cX V hH) m) :
    (f ∘ p1cP V hH 0) ((p1cX V hH).toBase m x) ∈ range (F.toBase m) := by
  rw [comp_apply, ← (p1cP V hH).toBase_comm]
  exact hmem m _

lemma p1c_levelMap_comp (hmem : ∀ m (x : E m), f (E.toBase m x) ∈ range (F.toBase m))
    (m : ℕ) : levelMap (f ∘ p1cP V hH 0) m = levelMap f m ∘ p1cP V hH m := by
  funext x
  refine levelMap_eq_of_toBase_eq ?_
  rw [comp_apply, toBase_levelMap (hmem m _), comp_apply, (p1cP V hH).toBase_comm]

lemma p1c_cd_comp (hmem : ∀ m (x : E m), f (E.toBase m x) ∈ range (F.toBase m))
    (hcd : ∀ m, ContDiff ℝ ∞ (levelMap f m)) (m : ℕ) :
    ContDiff ℝ ∞ (levelMap (f ∘ p1cP V hH 0) m) := by
  rw [p1c_levelMap_comp V hH hmem]
  exact (hcd m).comp (p1cP V hH m).contDiff

/-- **The linearization of `f ∘ P` is `Df(P x) ∘ P`.** -/
theorem p1c_derivOpAt_comp (hmem : ∀ m (x : E m), f (E.toBase m x) ∈ range (F.toBase m))
    (hcd : ∀ m, ContDiff ℝ ∞ (levelMap f m)) (x : (p1cX V hH) 1)
    (hs : x ∈ (p1cX V hH).smoothLvl 1) :
    derivOpAt (ncMap_isScSmooth_of (p1c_mem_comp V hH hmem) (p1c_cd_comp V hH hmem hcd))
        (show x ∈ (p1cX V hH).lvlSet univ 1 from mem_univ _) hs =
      (derivOpAt (ncMap_isScSmooth_of hmem hcd)
        (show p1cP V hH 1 x ∈ E.lvlSet univ 1 from mem_univ _)
        ((p1cP V hH).mapsTo_smoothLvl 1 hs)).comp (p1cP V hH) := by
  refine ScOperator.ext_base ?_
  rw [derivOpAt_zero]
  change _ = (derivOpAt _ _ _ 0).comp (p1cP V hH 0)
  rw [derivOpAt_zero, p1c_scDeriv_eq (p1c_mem_comp V hH hmem) (p1c_cd_comp V hH hmem hcd),
    p1c_scDeriv_eq hmem hcd, (p1cP V hH).toBase_comm]
  rw [fderiv_comp _ ((p1c_differentiable hcd) _) (p1cP V hH 0).differentiableAt,
    ContinuousLinearMap.fderiv]

variable [FiniteDimensional ℝ (E 0 ⧸ H)] {U : Set (E 0)} {n : ℤ}

/-- **`f ∘ P` on `P⁻¹(U)`**, with index `n + dim V − dim E₀/H`. -/
theorem P1cLvl.comp (h : P1cLvl f U n) :
    P1cLvl (f ∘ p1cP V hH 0) (p1cP V hH 0 ⁻¹' U) (n + finrank ℝ V - finrank ℝ (E 0 ⧸ H)) := by
  refine ⟨p1c_mem_comp V hH h.mem, p1c_cd_comp V hH h.mem h.cd, fun m x hx hfx => ?_,
    fun x hs hx => ?_⟩
  · rw [comp_apply, ← (p1cP V hH).toBase_comm] at hfx
    have hx' : E.toBase m (p1cP V hH m x) ∈ U := by
      rw [(p1cP V hH).toBase_comm]; exact hx
    have h1 := h.reg m _ hx' hfx
    rw [(p1cP V hH).toBase_comm] at h1
    exact (p1c_mem_range_toBase V hH).2 h1
  · rw [p1c_derivOpAt_comp V hH h.mem h.cd x hs]
    have hx' : E.toBase 1 (p1cP V hH 1 x) ∈ U := by
      rw [(p1cP V hH).toBase_comm]; exact hx
    obtain ⟨h1, h2⟩ := h.fred _ ((p1cP V hH).mapsTo_smoothLvl 1 hs) hx'
    obtain ⟨h3, h4⟩ := p1c_isScFredholm V hH h1
    exact ⟨h3, by rw [h4, h2]⟩

end Comp

end GWMemoir
