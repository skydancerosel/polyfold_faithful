import GWMemoir.P1NCDGen

/-!
# A finite-dimensional gluing parameter: the domain `V ⊕ E`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §§4.2–4.6
(pp. 101–134).  A chart at a nodal map with several nodes has a gluing parameter for every node,
and possibly a factor of moduli of the components; the filled section lives on `V ⊕ E` with `V`
a finite-dimensional real normed space (for `k` nodes `V = ℂ^k`).  This file sets up the domain
and the derivatives along `0 ⊕ E` and `V ⊕ 0`, replacing the single parameter `a ∈ ℂ` of
`GWMemoir.GlueProp423Lin` §§1–5 and `GWMemoir.P1NCDGen` by `p ∈ V`.

## Main definitions

* `parDom V E = V ⊕ E`, `parU V E r = {‖p‖ < r}`, `parMap T (p, η) = T_p η`,
  `parA V E = V ⊕ 0`, `parH V E = 0 ⊕ E`, `ParFamCompactAt`, `ParFamCompact`.
* For `V = ℂ` these are the definitions of `GWMemoir.GlueProp423Lin` by `rfl`:
  `parDom_complex`, `parU_complex`, `parMap_complex`, `parA_complex`, `parH_complex`,
  `parFamCompact_complex`.

## Main results

* `par_scDeriv_snd`, `par_levelDeriv_snd`: along `0 ⊕ E` the derivative of `parMap T` is `T_p`;
  `par_scDeriv_fst_zero`: along `V ⊕ 0` at `(p, 0)` it is `0`.
* `par_fredholmIndex_comp_snd`: `ind((b, x) ↦ u x) = dim V + ind u`.
* `par_isScFredholm_derivOpAt`: the linearization of `parMap T` at a smooth point is
  sc-Fredholm of index `ind T_p + dim V`; `par_prop_4_7`: Proposition 4.7 for `parMap T`.
* `nt_scDeriv_snd_zero`, `nt_scDeriv_fst`, **`nt_scDeriv_fill`**: for
  `f(p, x) = g(x) + h(p, x)` with `h(0, ·) = 0` and `t ↦ h(t b, 0)` of derivative `0` at `0`,
  `Df(0)(p, v) = Dg(0) v`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology Filter Module
open Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. The domain `V ⊕ E` -/

section Defs

variable (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- `V ⊕ E`, the gluing parameters and the section. -/
abbrev parDom (E : ScBanach) : ScBanach := (ScBanach.const V).prod E

/-- `{‖p‖ < r} ⊂ V ⊕ E`. -/
def parU (E : ScBanach) (r : ℝ) : Set ((parDom V E) 0) := {p | ‖p.1‖ < r}

/-- `A = V ⊕ 0`, the parameter directions. -/
def parA (E : ScBanach) : Submodule ℝ ((parDom V E) 0) := (⊤ : Submodule ℝ V).prod ⊥

/-- `H = 0 ⊕ E`, the section directions. -/
def parH (E : ScBanach) : Submodule ℝ ((parDom V E) 0) := (⊥ : Submodule ℝ V).prod ⊤

end Defs

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {E F : ScBanach}

/-- The filled section `(p, η) ↦ T_p η`. -/
def parMap (T : V → ScOperator E F) (p : (parDom V E) 0) : F 0 := T p.1 0 p.2

/-- **The compactness of the family** along convergent parameters `p_j → p₀` in `{‖p‖ < r}`:
a bounded sequence `h_j` in `E_m` with `T_{p_j} h_j = y_j + z_j`, `y_j → 0` in `F_m`, `z_j`
bounded in `F_{m+1}`, has a convergent subsequence in `E_m`. -/
def ParFamCompactAt (T : V → ScOperator E F) (r : ℝ) (p₀ : V) : Prop :=
  ∀ (m : ℕ) (a : ℕ → V) (h : ℕ → E m) (y : ℕ → F m) (z : ℕ → F (m + 1)),
    (∀ j, ‖a j‖ < r) → Tendsto a atTop (𝓝 p₀) → (∃ M : ℝ, ∀ j, ‖h j‖ ≤ M) →
    (∀ j, T (a j) m (h j) = y j + F.incl m (z j)) → Tendsto y atTop (𝓝 0) →
    (∃ M : ℝ, ∀ j, ‖z j‖ ≤ M) →
    ∃ (h₀ : E m) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (h ∘ φ) atTop (𝓝 h₀)

/-- `ParFamCompactAt` at every parameter of the ball. -/
def ParFamCompact (T : V → ScOperator E F) (r : ℝ) : Prop :=
  ∀ p₀ : V, ‖p₀‖ < r → ParFamCompactAt T r p₀

/-! ### The case `V = ℂ` -/

theorem parDom_complex (E : ScBanach) : parDom ℂ E = linFamDom E := rfl

theorem parU_complex (E : ScBanach) (r : ℝ) : parU ℂ E r = linFamU E r := rfl

theorem parMap_complex (T : ℂ → ScOperator E F) : parMap T = linFamMap T := rfl

theorem parA_complex (E : ScBanach) : parA ℂ E = linFamA E := rfl

theorem parH_complex (E : ScBanach) : parH ℂ E = linFamH E := rfl

theorem parFamCompact_complex (T : ℂ → ScOperator E F) (r : ℝ) :
    ParFamCompact T r ↔ LinFamCompact T r := Iff.rfl

/-! ### Levels -/

variable {r : ℝ}

lemma parDom_toBase (m : ℕ) (p : (parDom V E) m) :
    (parDom V E).toBase m p = ((p.1, E.toBase m p.2) : (parDom V E) 0) := by
  rw [ScBanach.prod_toBase, ScBanach.const_toBase]

lemma isOpen_parU : IsOpen (parU V E r) :=
  isOpen_lt (continuous_norm.comp continuous_fst) continuous_const

lemma isScDomain_parU : IsScDomain (parDom V E) (parU V E r) :=
  (relOpen_of_isOpen isOpen_parU).isScDomain

lemma mem_lvlSet_parU {m : ℕ} {p : (parDom V E) m} :
    p ∈ (parDom V E).lvlSet (parU V E r) m ↔ ‖p.1‖ < r := by
  rw [ScBanach.mem_lvlSet, parDom_toBase]; rfl

lemma par_zero_mem_lvlSet_parU (hr : 0 < r) (m : ℕ) :
    (0 : (parDom V E) m) ∈ (parDom V E).lvlSet (parU V E r) m := by
  rw [mem_lvlSet_parU]
  change ‖(0 : V)‖ < r
  rw [norm_zero]; exact hr

lemma par_shift_toBase_fst (m : ℕ) (p : (parDom V E) (m + 1)) :
    ((parDom V E).shift.toBase m p).1 = p.1 := by
  have h := (parDom V E).shift_toBase m p
  rw [parDom_toBase, parDom_toBase] at h
  exact (congrArg Prod.fst h).symm

lemma par_shift_toBase_snd (m : ℕ) (p : (parDom V E) (m + 1)) :
    E.toBase 1 ((parDom V E).shift.toBase m p).2 = E.toBase m (E.incl m p.2) := by
  have h := (parDom V E).shift_toBase m p
  rw [parDom_toBase, parDom_toBase] at h
  exact (congrArg Prod.snd h).symm

/-- `(b, 0)` is a smooth point of `V ⊕ E`. -/
lemma par_mem_smooth_fst (b : V) : ((b, 0) : (parDom V E) 0) ∈ (parDom V E).smooth := by
  rw [ScScale.mem_smooth_iff]
  intro m
  exact ⟨((b, 0) : (parDom V E) m), by rw [parDom_toBase, map_zero]⟩

/-- The second component of a smooth point of `V ⊕ E` is a smooth point of `E`. -/
lemma par_snd_mem_smooth {p : (parDom V E) 0} (hp : p ∈ (parDom V E).smooth) :
    p.2 ∈ E.smooth := by
  refine (ScScale.mem_smooth_iff _).2 fun m => ?_
  obtain ⟨q, hq⟩ := (ScScale.mem_smooth_iff _).1 hp m
  rw [parDom_toBase] at hq
  exact ⟨q.2, congrArg Prod.snd hq⟩

variable (T : V → ScOperator E F)

lemma levelMap_parMap (m : ℕ) (p : (parDom V E) m) :
    levelMap (parMap T) m p = T p.1 m p.2 :=
  levelMap_eq_of_toBase_eq (by rw [parDom_toBase, (T p.1).toBase_comm]; rfl)

/-! ## 2. The derivative along `0 ⊕ E` and along `V ⊕ 0` -/

variable {T}

lemma par_hasFDerivAt (hf : IsScSmooth (parU V E r) (parMap T)) {x : (parDom V E) 1}
    (hx : x ∈ (parDom V E).lvlSet (parU V E r) 1) :
    HasFDerivAt (parMap T ∘ (parDom V E).toBase 1)
      ((scDeriv (parU V E r) (parMap T) x).comp ((parDom V E).toBase 1)) x :=
  p1ncd_hasFDerivAt isOpen_parU hf.isSc1 hx

/-- **The derivative along `0 ⊕ E` is `T_p`**: `Df(p, η)(0, h) = T_p h`. -/
theorem par_scDeriv_snd (hf : IsScSmooth (parU V E r) (parMap T)) {x : (parDom V E) 1}
    (hx : x ∈ (parDom V E).lvlSet (parU V E r) 1) (h : E 0) :
    scDeriv (parU V E r) (parMap T) x ((0 : V), h) = T x.1 0 h := by
  set D := scDeriv (parU V E r) (parMap T) x
  have hk : ∀ k : E 1, D ((0 : V), E.toBase 1 k) = T x.1 0 (E.toBase 1 k) := fun k => by
    have h1 := hasDerivAt_line (par_hasFDerivAt hf hx) (((0 : V), k) : (parDom V E) 1)
    have e : (fun t : ℝ => (parMap T ∘ (parDom V E).toBase 1) (x + t • ((0 : V), k))) =
        fun t : ℝ => T x.1 0 (E.toBase 1 x.2) + t • T x.1 0 (E.toBase 1 k) := by
      funext t
      rw [Function.comp_apply, map_add, map_smul, parDom_toBase, parDom_toBase]
      simp [parMap]
    rw [e] at h1
    have h2 : HasDerivAt (fun t : ℝ => T x.1 0 (E.toBase 1 x.2) + t • T x.1 0 (E.toBase 1 k))
        (T x.1 0 (E.toBase 1 k)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (T x.1 0 (E.toBase 1 k))).const_add
        (T x.1 0 (E.toBase 1 x.2))
    have := h1.unique h2
    rw [ContinuousLinearMap.comp_apply, parDom_toBase] at this
    exact this
  have hd : DenseRange (E.toBase 1) := E.denseRange_inclK 0 1
  have := hd.equalizer (g := fun h => D ((0 : V), h)) (h := fun h => T x.1 0 h)
    (D.continuous.comp (Continuous.prodMk continuous_const continuous_id))
    (T x.1 0).continuous (funext hk)
  exact congrFun this h

/-- **The derivative along `V ⊕ 0` at `(p, 0)` vanishes**: `f(p, 0) = 0`. -/
theorem par_scDeriv_fst_zero (hf : IsScSmooth (parU V E r) (parMap T))
    {x : (parDom V E) 1} (hx : x ∈ (parDom V E).lvlSet (parU V E r) 1) (hx2 : x.2 = 0)
    (b : V) : scDeriv (parU V E r) (parMap T) x (b, 0) = 0 := by
  have h1 := hasDerivAt_line (par_hasFDerivAt hf hx) ((b, 0) : (parDom V E) 1)
  have e : (fun t : ℝ => (parMap T ∘ (parDom V E).toBase 1) (x + t • (b, 0))) =
      fun _ : ℝ => (0 : F 0) := by
    funext t
    rw [Function.comp_apply, map_add, map_smul, parDom_toBase, parDom_toBase]
    simp [parMap, hx2]
  rw [e] at h1
  have := h1.unique (hasDerivAt_const (0 : ℝ) (0 : F 0))
  rw [ContinuousLinearMap.comp_apply, parDom_toBase] at this
  simpa using this

/-- **The level operators along `0 ⊕ E`**: `Df(p, η)(0, h) = T_p h` on level `m`. -/
theorem par_levelDeriv_snd (hf : IsScSmooth (parU V E r) (parMap T)) {m : ℕ}
    {x : (parDom V E) (m + 1)} (hx : x ∈ (parDom V E).lvlSet (parU V E r) (m + 1))
    (h : E m) :
    levelDeriv (scDeriv (parU V E r) (parMap T)) m x ((0 : V), h) = T x.1 m h := by
  apply F.toBase_injective m
  rw [hf.isSc1.isSc1With_scDeriv.toBase_levelDeriv hx, parDom_toBase]
  have hx' : (parDom V E).shift.toBase m x ∈ (parDom V E).lvlSet (parU V E r) 1 :=
    (parDom V E).mem_lvlSet_shift_toBase.2 hx
  change scDeriv (parU V E r) (parMap T) ((parDom V E).shift.toBase m x)
    ((0 : V), E.toBase m h) = _
  rw [par_scDeriv_snd hf hx', par_shift_toBase_fst, (T x.1).toBase_comm]

lemma par_scDeriv_apply (hf : IsScSmooth (parU V E r) (parMap T)) {x : (parDom V E) 1}
    (hx : x ∈ (parDom V E).lvlSet (parU V E r) 1) (p : (parDom V E) 0) :
    scDeriv (parU V E r) (parMap T) x p =
      T x.1 0 p.2 + scDeriv (parU V E r) (parMap T) x (p.1, 0) := by
  have e : p = ((0 : V), p.2) + (p.1, 0) := by ext <;> simp
  conv_lhs => rw [e]
  rw [map_add, par_scDeriv_snd hf hx]

/-! ## 3. Fredholm operators with a finite-dimensional parameter -/

section CompSnd

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (u : X →L[ℝ] Y)

/-- The kernel of `(b, x) ↦ u x` is `V × ker u`. -/
def parKerCompSndEquiv :
    LinearMap.ker ((u.comp (ContinuousLinearMap.snd ℝ V X) : V × X →L[ℝ] Y) : V × X →ₗ[ℝ] Y)
      ≃ₗ[ℝ] V × LinearMap.ker (u : X →ₗ[ℝ] Y) where
  toFun p := (p.1.1, ⟨p.1.2, p.2⟩)
  invFun q := ⟨(q.1, q.2.1), q.2.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

lemma par_range_comp_snd :
    LinearMap.range ((u.comp (ContinuousLinearMap.snd ℝ V X) : V × X →L[ℝ] Y) : V × X →ₗ[ℝ] Y) =
      LinearMap.range (u : X →ₗ[ℝ] Y) := by
  ext y
  simp only [LinearMap.mem_range, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', Prod.exists, exists_const]

/-- `(b, x) ↦ u x` is Fredholm when `u` is. -/
theorem par_isFredholm_comp_snd (hu : u.IsFredholm) :
    (u.comp (ContinuousLinearMap.snd ℝ V X)).IsFredholm := by
  have := hu.finite_ker
  refine isFredholm_of_banach _ ?_ ?_ ?_
  · exact LinearEquiv.finiteDimensional (parKerCompSndEquiv (V := V) u).symm
  · change IsClosed (LinearMap.range ((u.comp (ContinuousLinearMap.snd ℝ V X) :
      V × X →L[ℝ] Y) : V × X →ₗ[ℝ] Y) : Set Y)
    rw [par_range_comp_snd]; exact hu.isClosed_range
  · change (LinearMap.range ((u.comp (ContinuousLinearMap.snd ℝ V X) : V × X →L[ℝ] Y) :
      V × X →ₗ[ℝ] Y)).CoFG
    rw [par_range_comp_snd]; exact hu.finite_coker

/-- `ind((b, x) ↦ u x) = dim V + ind u`. -/
theorem par_fredholmIndex_comp_snd (hu : u.IsFredholm) :
    fredholmIndex (u.comp (ContinuousLinearMap.snd ℝ V X)) =
      (finrank ℝ V : ℤ) + fredholmIndex u := by
  have := hu.finite_ker
  unfold fredholmIndex linIndex
  rw [(parKerCompSndEquiv (V := V) u).finrank_eq, par_range_comp_snd, Module.finrank_prod]
  push_cast
  ring

end CompSnd

/-! ## 4. The linearization of `parMap T` at a smooth point -/

/-- **Bullet (1) of Proposition 4.23 for the family**: at a smooth point `(p, η)` the
linearization of `parMap T` is sc-Fredholm, of index `ind T_p + dim V`. -/
theorem par_isScFredholm_derivOpAt (hf : IsScSmooth (parU V E r) (parMap T))
    {x : (parDom V E) 1} (hx : x ∈ (parDom V E).lvlSet (parU V E r) 1)
    (hs : x ∈ (parDom V E).smoothLvl 1) (hT : IsScFredholm (T x.1)) :
    IsScFredholm (derivOpAt hf hx hs) ∧
      scIndex (derivOpAt hf hx hs) = scIndex (T x.1) + finrank ℝ V := by
  set L := derivOpAt hf hx hs with hL
  set c : V →L[ℝ] F 0 := (L 0).comp (ContinuousLinearMap.inl ℝ V (E 0)) with hc
  have hL0 : L 0 = (T x.1 0).comp (ContinuousLinearMap.snd ℝ V (E 0)) +
      c.comp (ContinuousLinearMap.fst ℝ V (E 0)) := by
    refine ContinuousLinearMap.ext fun p => ?_
    rw [hL, derivOpAt_zero, par_scDeriv_apply hf hx]
    simp [hc, hL, derivOpAt_zero]
  have hcomp : IsCompactOperator (c.comp (ContinuousLinearMap.fst ℝ V (E 0))) :=
    (isCompactOperator_of_finiteDimensional_range c).comp_clm _
  obtain ⟨hF, hreg⟩ := isScFredholm_iff.1 hT
  have hF0 : (L 0).IsFredholm := by
    rw [hL0]; exact isFredholm_add_isCompactOperator (par_isFredholm_comp_snd _ hF) hcomp
  have hsm : ∀ b, c b ∈ F.smooth := fun b => L.map_smooth (par_mem_smooth_fst b)
  refine ⟨isScFredholm_of_isRegularizing hF0 fun m e he => ?_, ?_⟩
  · have hc' : c e.1 ∈ range (F.toBase m) := (ScScale.mem_smooth_iff _).1 (hsm e.1) m
    have hT' : T x.1 0 e.2 ∈ range (F.toBase m) := by
      obtain ⟨y₁, hy₁⟩ := he
      obtain ⟨y₂, hy₂⟩ := hc'
      refine ⟨y₁ - y₂, ?_⟩
      rw [map_sub, hy₁, hy₂, hL0]
      simp
    obtain ⟨y, hy⟩ := hreg m e.2 hT'
    exact ⟨((e.1, y) : (parDom V E) m), by rw [parDom_toBase, hy]⟩
  · rw [scIndex_eq_fredholmIndex, scIndex_eq_fredholmIndex, hL0,
      fredholmIndex_add_isCompactOperator (par_isFredholm_comp_snd _ hF) hcomp,
      par_fredholmIndex_comp_snd _ hF]
    ring

/-- **Proposition 4.7 for the family**: `parMap T` is sc-smooth (given) and regularizing, since
every `T_p` is. -/
theorem par_prop_4_7 (hf : IsScSmooth (parU V E r) (parMap T))
    (hT : ∀ p : V, ‖p‖ < r → IsScFredholm (T p)) : Prop_4_7 (parU V E r) (parMap T) := by
  refine ⟨hf, fun m x hx hfx => ?_⟩
  rw [parDom_toBase] at hfx ⊢
  obtain ⟨y, hy⟩ := (hT x.1 (mem_lvlSet_parU.1 hx)).isRegularizing (m + 1) (E.toBase m x.2) hfx
  exact ⟨((x.1, y) : (parDom V E) (m + 1)), by rw [parDom_toBase, hy]⟩

/-! ## 5. The splitting `V ⊕ E = A ⊕ H` -/

lemma par_fst_eq_zero_of_mem_H {m : ℕ} {h : (parDom V E) m}
    (hh : h ∈ (parDom V E).levelSub (parH V E) m) : h.1 = 0 := by
  rw [ScBanach.mem_levelSub, parDom_toBase] at hh
  exact (Submodule.mem_bot ℝ).1 hh.1

lemma par_snd_eq_zero_of_mem_A {m : ℕ} {a : (parDom V E) m}
    (ha : (parDom V E).toBase m a ∈ parA V E) : a.2 = 0 := by
  rw [parDom_toBase] at ha
  exact E.toBase_injective m (by rw [map_zero]; exact (Submodule.mem_bot ℝ).1 ha.2)

lemma par_eq_of_mem_H {m : ℕ} {h : (parDom V E) m}
    (hh : h ∈ (parDom V E).levelSub (parH V E) m) : h = ((0 : V), h.2) :=
  Prod.ext (par_fst_eq_zero_of_mem_H hh) rfl

lemma par_mem_levelSub_H {m : ℕ} (v : E m) :
    (((0 : V), v) : (parDom V E) m) ∈ (parDom V E).levelSub (parH V E) m := by
  rw [ScBanach.mem_levelSub, parDom_toBase]
  exact ⟨(Submodule.mem_bot ℝ).2 rfl, Submodule.mem_top⟩

lemma par_isScSplitting : (parDom V E).IsScSplitting (parA V E) (parH V E) :=
  IsScSplitting.prod (ScBanach.const V).isScSplitting_bot_top.symm E.isScSplitting_bot_top

instance : FiniteDimensional ℝ (parA V E) := by
  refine FiniteDimensional.of_injective
    ({ toFun := fun p => p.1.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      parA V E →ₗ[ℝ] V) fun p q h => Subtype.ext (Prod.ext h ?_)
  rw [(Submodule.mem_bot ℝ).1 p.2.2, (Submodule.mem_bot ℝ).1 q.2.2]

/-! ## 6. The linearization at the centre of `g(x) + h(p, x)` -/

section Fill

variable {h : (parDom V E) 0 → F 0}

/-- **The derivative along `0 ⊕ E` of a map vanishing on `0 ⊕ E`**: if `h(0, x) = 0` for all
`x`, then `Dh(0)(0, v) = 0`. -/
theorem nt_scDeriv_snd_zero (hr : 0 < r) (hh : IsSc1 (parU V E r) h)
    (hz : ∀ x : E 0, h ((0 : V), x) = 0) (v : E 0) :
    scDeriv (parU V E r) h (0 : (parDom V E) 1) ((0 : V), v) = 0 := by
  set D := scDeriv (parU V E r) h (0 : (parDom V E) 1)
  have hk : ∀ k : E 1, D ((0 : V), E.toBase 1 k) = 0 := fun k => by
    have h1 := hasDerivAt_line (p1ncd_hasFDerivAt isOpen_parU hh
      (par_zero_mem_lvlSet_parU hr 1)) (((0 : V), k) : (parDom V E) 1)
    have e : (fun t : ℝ => (h ∘ (parDom V E).toBase 1) (0 + t • (((0 : V), k) :
        (parDom V E) 1))) = fun _ : ℝ => (0 : F 0) := by
      funext t
      rw [Function.comp_apply, zero_add, map_smul, parDom_toBase]
      change h (t • ((0 : V), E.toBase 1 k)) = 0
      rw [Prod.smul_mk, smul_zero]
      exact hz _
    rw [e] at h1
    have := h1.unique (hasDerivAt_const (0 : ℝ) (0 : F 0))
    rw [ContinuousLinearMap.comp_apply, parDom_toBase] at this
    exact this
  have hd : DenseRange (E.toBase 1) := E.denseRange_inclK 0 1
  have := hd.equalizer (g := fun w => D ((0 : V), w)) (h := fun _ => (0 : F 0))
    (D.continuous.comp (Continuous.prodMk continuous_const continuous_id))
    continuous_const (funext hk)
  exact congrFun this v

/-- The curve `t ↦ h(t b, 0)` has the derivative `Dh(0)(b, 0)` at `t = 0`. -/
theorem nt_hasDerivAt_fst (hr : 0 < r) (hh : IsSc1 (parU V E r) h) (b : V) :
    HasDerivAt (fun t : ℝ => h (t • b, (0 : E 0)))
      (scDeriv (parU V E r) h (0 : (parDom V E) 1) (b, (0 : E 0))) 0 := by
  have h1 := hasDerivAt_line (p1ncd_hasFDerivAt isOpen_parU hh (par_zero_mem_lvlSet_parU hr 1))
    ((b, 0) : (parDom V E) 1)
  have e : (fun t : ℝ => (h ∘ (parDom V E).toBase 1) (0 + t • ((b, 0) :
      (parDom V E) 1))) = fun t : ℝ => h (t • b, (0 : E 0)) := by
    funext t
    rw [Function.comp_apply, zero_add, map_smul, parDom_toBase, map_zero]
    change h (t • (b, (0 : E 0))) = _
    rw [Prod.smul_mk, smul_zero]
  rw [e, ContinuousLinearMap.comp_apply, parDom_toBase, map_zero] at h1
  exact h1

/-- **The derivative along `V ⊕ 0`**: `Dh(0)(b, 0)` is the derivative at `t = 0` of
`t ↦ h(t b, 0)`. -/
theorem nt_scDeriv_fst (hr : 0 < r) (hh : IsSc1 (parU V E r) h) (b : V) {d : F 0}
    (hd : HasDerivAt (fun t : ℝ => h (t • b, (0 : E 0))) d 0) :
    scDeriv (parU V E r) h (0 : (parDom V E) 1) (b, (0 : E 0)) = d :=
  (nt_hasDerivAt_fst hr hh b).unique hd

/-- **The linearization at the centre of `f(p, x) = g(x) + h(p, x)`**: let `g` be of class sc¹
on an open `W ∋ 0` of `E`, `h` of class sc¹ on `{‖p‖ < r}`, with `h(0, x) = 0` for all `x`
and `t ↦ h(t b, 0)` of derivative `0` at `t = 0` for every `b ∈ V`, and let `f` be of class
sc¹ on `{‖p‖ < r} × W` with `f(p, x) = g(x) + h(p, x)` there.  Then `Df(0)(p, v) = Dg(0) v`. -/
theorem nt_scDeriv_fill (hr : 0 < r) {W : Set (E 0)} (hW : IsOpen W) (h0 : (0 : E 0) ∈ W)
    {g : E 0 → F 0} (hg : IsSc1 W g) (hh : IsSc1 (parU V E r) h)
    (hz : ∀ x : E 0, h ((0 : V), x) = 0)
    (hfl : ∀ b : V, HasDerivAt (fun t : ℝ => h (t • b, (0 : E 0))) 0 0)
    {f : (parDom V E) 0 → F 0} (hf : IsSc1 (parU V E r ∩ {p | p.2 ∈ W}) f)
    (heq : ∀ p ∈ parU V E r ∩ {p : (parDom V E) 0 | p.2 ∈ W}, f p = g p.2 + h p)
    (hx0 : (0 : (parDom V E) 1) ∈ (parDom V E).lvlSet (parU V E r ∩ {p | p.2 ∈ W}) 1)
    (p : (parDom V E) 0) :
    scDeriv (parU V E r ∩ {p | p.2 ∈ W}) f (0 : (parDom V E) 1) p =
      scDeriv W g (0 : E 1) p.2 := by
  have hUo : IsOpen (parU V E r ∩ {p : (parDom V E) 0 | p.2 ∈ W}) :=
    isOpen_parU.inter (hW.preimage continuous_snd)
  set sn1 : (parDom V E) 1 →L[ℝ] E 1 := ContinuousLinearMap.snd ℝ V (E 1) with hsn1
  set sn0 : (parDom V E) 0 →L[ℝ] E 0 := ContinuousLinearMap.snd ℝ V (E 0) with hsn0
  have hg' : HasFDerivAt (g ∘ E.toBase 1) ((scDeriv W g (0 : E 1)).comp (E.toBase 1))
      (sn1 (0 : (parDom V E) 1)) := by
    rw [map_zero]; exact p1ncd_hasFDerivAt hW hg (p1ncd_zero_mem_lvlSet h0)
  have h1 := hg'.comp (0 : (parDom V E) 1) sn1.hasFDerivAt
  have h2 := p1ncd_hasFDerivAt isOpen_parU hh (par_zero_mem_lvlSet_parU hr 1)
  have h3 := h1.add h2
  have hD : ((scDeriv W g (0 : E 1)).comp (E.toBase 1)).comp sn1 +
      (scDeriv (parU V E r) h (0 : (parDom V E) 1)).comp ((parDom V E).toBase 1) =
      ((scDeriv W g (0 : E 1)).comp sn0 +
        scDeriv (parU V E r) h (0 : (parDom V E) 1)).comp ((parDom V E).toBase 1) := by
    refine ContinuousLinearMap.ext fun x => ?_
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply]
    rw [parDom_toBase]
    rfl
  rw [hD] at h3
  have h4 : HasFDerivAt (f ∘ (parDom V E).toBase 1)
      (((scDeriv W g (0 : E 1)).comp sn0 +
        scDeriv (parU V E r) h (0 : (parDom V E) 1)).comp ((parDom V E).toBase 1))
      (0 : (parDom V E) 1) := by
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [((parDom V E).isOpen_lvlSet hUo 1).mem_nhds hx0] with x hx
    have e := heq _ hx
    rw [parDom_toBase] at e
    change f ((parDom V E).toBase 1 x) = g (E.toBase 1 x.2) + h ((parDom V E).toBase 1 x)
    rw [parDom_toBase]
    exact e
  rw [p1ncd_scDeriv_eq hUo hf hx0 h4]
  have e : p = ((0 : V), p.2) + (p.1, (0 : E 0)) := by ext <;> simp
  change scDeriv W g (0 : E 1) p.2 + scDeriv (parU V E r) h (0 : (parDom V E) 1) p = _
  conv_lhs =>
    rw [e, map_add, nt_scDeriv_snd_zero hr hh hz, nt_scDeriv_fst hr hh p.1 (hfl p.1)]
  simp

end Fill

end GWMemoir
