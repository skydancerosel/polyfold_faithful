import GWMemoir.NTPatchAbs2

/-!
# A linear isometry of the parameter space

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.8,
4.23 and 4.25 (pp. 102–121) and Theorem 1.12 (p. 9).  Let `f` be a filled section on `V ⊕ E`
and `L : V' ≃ V` a linear isometry of finite-dimensional parameter spaces.  The section
`(p', x) ↦ f(L p', x)` on `V' ⊕ E` has the same properties as `f`: sc-smoothness, the four
propositions with `A = V' ⊕ 0`, `H = 0 ⊕ E`, the index, and the transversality at the centre.
The norm of `V'` enters Propositions 4.23 and 4.25, so `L` is an isometry; for `V = Fin 2 → ℂ`
and `V' = ℂ × ℂ` (both with the sup norm) this is `(a₁, a₂) ↦ ![a₁, a₂]`.

## Main results

* `p1ccrRe L E`: the sc-operator `(p', x) ↦ (L p', x)`; `p1ccrRe_norm` (an isometry on every
  level), `p1ccrRe_apply_symm`, `p1ccrRe_symm_apply`;
* `p1ccr_scDeriv_re`, `p1ccr_levelDeriv_re`, **`p1ccr_derivOpAt_re`**: the derivatives of
  `f ∘ (L × id)` are those of `f` composed with `L × id`;
* **`PFCore.p1ccrReparam`**: `PFCore V U f n → PFCore V' ((L × id)⁻¹ U) (f ∘ (L × id)) n`;
* `P1CCRConcl V U f K n dk dK hx0`: the conclusions of `GWMemoir.nt_main` for a section on
  `V ⊕ E` (the shape of `GWMemoir.NTFinMain`), with the kernel `K` of `D'`;
* **`P1CCRConcl.reparam`**: these conclusions pass to `f ∘ (L × id)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology ContDiff
open Set Function Filter Module Topology
open Polyfold

noncomputable section

namespace GWMemoir

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {E F : ScBanach}

/-! ## 1. The change of parameters -/

/-- **The change of parameters** `(p', x) ↦ (L p', x)` from `V' ⊕ E` to `V ⊕ E`. -/
def p1ccrRe (L : V' ≃ₗᵢ[ℝ] V) (E : ScBanach) : ScOperator (parDom V' E) (parDom V E) where
  lvl m := (L.toContinuousLinearEquiv : V' →L[ℝ] V).prodMap (ContinuousLinearMap.id ℝ (E m))
  incl_comm _ _ := rfl

variable (L : V' ≃ₗᵢ[ℝ] V)

lemma p1ccrRe_apply (m : ℕ) (z : (parDom V' E) m) : p1ccrRe L E m z = (L z.1, z.2) := rfl

lemma p1ccrRe_norm (m : ℕ) (z : (parDom V' E) m) : ‖p1ccrRe L E m z‖ = ‖z‖ := by
  rw [p1ccrRe_apply, Prod.norm_def, Prod.norm_def, L.norm_map]

lemma p1ccrRe_apply_symm (m : ℕ) (z : (parDom V E) m) :
    p1ccrRe L E m (p1ccrRe L.symm E m z) = z := by
  rw [p1ccrRe_apply, p1ccrRe_apply, LinearIsometryEquiv.apply_symm_apply]

lemma p1ccrRe_symm_apply (m : ℕ) (z : (parDom V' E) m) :
    p1ccrRe L.symm E m (p1ccrRe L E m z) = z := by
  rw [p1ccrRe_apply, p1ccrRe_apply, LinearIsometryEquiv.symm_apply_apply]

/-- `L × id` on level `m` as a continuous linear equivalence. -/
def p1ccrReEquiv (E : ScBanach) (m : ℕ) : (parDom V' E) m ≃L[ℝ] (parDom V E) m :=
  L.toContinuousLinearEquiv.prodCongr (ContinuousLinearEquiv.refl ℝ (E m))

lemma p1ccrReEquiv_apply (m : ℕ) (z : (parDom V' E) m) :
    p1ccrReEquiv L E m z = p1ccrRe L E m z := rfl

lemma p1ccrRe_mem_A {q : (parDom V' E) 0} (hq : q ∈ parA V' E) :
    p1ccrRe L E 0 q ∈ parA V E :=
  Submodule.mem_prod.2 ⟨Submodule.mem_top, (Submodule.mem_prod.1 hq).2⟩

lemma p1ccrRe_mem_H {q : (parDom V' E) 0} (hq : q ∈ parH V' E) :
    p1ccrRe L E 0 q ∈ parH V E := by
  refine Submodule.mem_prod.2 ⟨(Submodule.mem_bot ℝ).2 ?_, Submodule.mem_top⟩
  rw [p1ccrRe_apply, (Submodule.mem_bot ℝ).1 (Submodule.mem_prod.1 hq).1, map_zero]

lemma p1ccrRe_mem_levelSub_H {m : ℕ} {q : (parDom V' E) m}
    (hq : q ∈ (parDom V' E).levelSub (parH V' E) m) :
    p1ccrRe L E m q ∈ (parDom V E).levelSub (parH V E) m := by
  rw [ScBanach.mem_levelSub, (p1ccrRe L E).toBase_comm]
  exact p1ccrRe_mem_H L hq

/-! ## 2. The derivatives of `f ∘ (L × id)` -/

section Deriv

variable {U : Set ((parDom V E) 0)} {f : (parDom V E) 0 → F 0} (hU : IsOpen U)
  (hgs : IsScSmooth U f)

local notation "P" => p1ccrRe L E
local notation "U'" => (p1ccrRe L E 0) ⁻¹' U

include hU in
lemma p1ccr_isOpen_re : IsOpen U' := hU.preimage (P 0).continuous

lemma p1ccr_mem_lvlSet_re {m : ℕ} {x : (parDom V' E) m} :
    x ∈ (parDom V' E).lvlSet U' m ↔ P m x ∈ (parDom V E).lvlSet U m := by
  rw [ScBanach.mem_lvlSet, ScBanach.mem_lvlSet, (p1ccrRe L E).toBase_comm]; rfl

lemma p1ccr_mem_smoothLvl_re {x : (parDom V' E) 1}
    (hs : x ∈ (parDom V' E).smoothLvl 1) : P 1 x ∈ (parDom V E).smoothLvl 1 := by
  change (parDom V E).toBase 1 (P 1 x) ∈ (parDom V E).smooth
  rw [(p1ccrRe L E).toBase_comm]
  exact (p1ccrRe L E).map_smooth hs

include hU hgs in
lemma p1ccr_isScSmooth_re : IsScSmooth U' (f ∘ P 0) :=
  hgs.comp (relOpen_of_isOpen (p1ccr_isOpen_re L hU)).isScDomain
    (relOpen_of_isOpen hU).isScDomain
    ((p1ccrRe L E).isScSmooth (relOpen_of_isOpen (p1ccr_isOpen_re L hU)).isScDomain)
    (fun _ hx => hx)

include hU in
/-- **The derivative of `f ∘ (L × id)`**: `D(f ∘ P)(x) = D f(P x) ∘ P`. -/
theorem p1ccr_scDeriv_re (hgs' : IsScSmooth U' (f ∘ P 0)) (hgs : IsScSmooth U f)
    {x : (parDom V' E) 1} (hx : x ∈ (parDom V' E).lvlSet U' 1) :
    scDeriv U' (f ∘ P 0) x = (scDeriv U f (P 1 x)).comp (P 0) := by
  refine p1ncd_scDeriv_eq (p1ccr_isOpen_re L hU) hgs'.isSc1 hx ?_
  have h1 := (p1ncd_hasFDerivAt hU hgs.isSc1 ((p1ccr_mem_lvlSet_re L).1 hx)).comp x
    (P 1).hasFDerivAt
  have e1 : (f ∘ (parDom V E).toBase 1) ∘ P 1 = (f ∘ P 0) ∘ (parDom V' E).toBase 1 :=
    funext fun y => by simp only [Function.comp_apply, (p1ccrRe L E).toBase_comm]
  have e2 : ((scDeriv U f (P 1 x)).comp ((parDom V E).toBase 1)).comp (P 1) =
      ((scDeriv U f (P 1 x)).comp (P 0)).comp ((parDom V' E).toBase 1) :=
    ContinuousLinearMap.ext fun y => by
      simp only [ContinuousLinearMap.comp_apply, (p1ccrRe L E).toBase_comm]
  rw [e1, e2] at h1
  exact h1

include hU in
/-- **The level operators of `f ∘ (L × id)`**: `D(f ∘ P)(x) h = D f(P x)(P h)` on level `m`. -/
theorem p1ccr_levelDeriv_re (hgs' : IsScSmooth U' (f ∘ P 0)) (hgs : IsScSmooth U f) {m : ℕ}
    {x : (parDom V' E) (m + 1)} (hx : x ∈ (parDom V' E).lvlSet U' (m + 1))
    (v : (parDom V' E) m) :
    levelDeriv (scDeriv U' (f ∘ P 0)) m x v =
      levelDeriv (scDeriv U f) m (P (m + 1) x) (P m v) := by
  have hPx : P (m + 1) x ∈ (parDom V E).lvlSet U (m + 1) := (p1ccr_mem_lvlSet_re L).1 hx
  apply F.toBase_injective m
  rw [hgs'.isSc1.isSc1With_scDeriv.toBase_levelDeriv hx,
    hgs.isSc1.isSc1With_scDeriv.toBase_levelDeriv hPx,
    p1ccr_scDeriv_re L hU hgs' hgs ((parDom V' E).mem_lvlSet_shift_toBase.2 hx),
    ContinuousLinearMap.comp_apply, nt_op_shift_toBase, (p1ccrRe L E).toBase_comm]

include hU in
/-- **The linearization of `f ∘ (L × id)` on level `0`**: `D(f ∘ P)(x) q = D f(P x)(P q)`. -/
theorem p1ccr_derivOpAt_re (hgs' : IsScSmooth U' (f ∘ P 0)) {x : (parDom V' E) 1}
    (hx : x ∈ (parDom V' E).lvlSet U' 1) (hs : x ∈ (parDom V' E).smoothLvl 1)
    (hPx : P 1 x ∈ (parDom V E).lvlSet U 1) (hPs : P 1 x ∈ (parDom V E).smoothLvl 1)
    (q : (parDom V' E) 0) :
    derivOpAt hgs' hx hs 0 q = derivOpAt hgs hPx hPs 0 (P 0 q) := by
  rw [derivOpAt_zero, derivOpAt_zero, p1ccr_scDeriv_re L hU hgs' hgs hx]
  rfl

include hU in
/-- `p1ccr_derivOpAt_re` at a point `y = P x`. -/
theorem p1ccr_derivOpAt_re' (hgs' : IsScSmooth U' (f ∘ P 0)) {x : (parDom V' E) 1}
    (hx : x ∈ (parDom V' E).lvlSet U' 1) (hs : x ∈ (parDom V' E).smoothLvl 1)
    {y : (parDom V E) 1} (hy : P 1 x = y) (hyU : y ∈ (parDom V E).lvlSet U 1)
    (hys : y ∈ (parDom V E).smoothLvl 1) (q : (parDom V' E) 0) :
    derivOpAt hgs' hx hs 0 q = derivOpAt hgs hyU hys 0 (P 0 q) := by
  subst hy
  exact p1ccr_derivOpAt_re L hU hgs hgs' hx hs hyU hys q

include hU in
/-- **The linearization of `f ∘ (L × id)`**: if the linearization of `f` at `P x` is
sc-Fredholm, then that of `f ∘ P` at `x` is sc-Fredholm of the same index. -/
theorem p1ccr_isScFredholm_re (hgs' : IsScSmooth U' (f ∘ P 0)) {x : (parDom V' E) 1}
    (hx : x ∈ (parDom V' E).lvlSet U' 1) (hs : x ∈ (parDom V' E).smoothLvl 1)
    (hPx : P 1 x ∈ (parDom V E).lvlSet U 1) (hPs : P 1 x ∈ (parDom V E).smoothLvl 1)
    (hT : IsScFredholm (derivOpAt hgs hPx hPs)) :
    IsScFredholm (derivOpAt hgs' hx hs) ∧
      scIndex (derivOpAt hgs' hx hs) = scIndex (derivOpAt hgs hPx hPs) := by
  set T := derivOpAt hgs hPx hPs with hT'
  set T' := derivOpAt hgs' hx hs with hT''
  have hL0 : T' 0 = (ContinuousLinearEquiv.refl ℝ (F 0) : F 0 →L[ℝ] F 0) ∘L (T 0) ∘L
      (p1ccrReEquiv L E 0 : (parDom V' E) 0 →L[ℝ] (parDom V E) 0) :=
    ContinuousLinearMap.ext fun q => p1ccr_derivOpAt_re L hU hgs hgs' hx hs hPx hPs q
  obtain ⟨hF, hreg⟩ := isScFredholm_iff.1 hT
  obtain ⟨h1, h2⟩ := p1ncf_isFredholm_conj hF (p1ccrReEquiv L E 0)
    (ContinuousLinearEquiv.refl ℝ (F 0))
  refine ⟨isScFredholm_of_isRegularizing (by rw [hL0]; exact h1) fun m e he => ?_, ?_⟩
  · have he' : T 0 (P 0 e) ∈ range (F.toBase m) := by
      have : T' 0 e = T 0 (P 0 e) := by rw [hL0]; rfl
      rw [← this]; exact he
    obtain ⟨y, hy⟩ := hreg m (P 0 e) he'
    refine ⟨p1ccrRe L.symm E m y, ?_⟩
    rw [(p1ccrRe L.symm E).toBase_comm, hy, p1ccrRe_symm_apply]
  · rw [scIndex_eq_fredholmIndex, scIndex_eq_fredholmIndex, hL0, h2]

end Deriv

/-! ## 3. The propositions for `f ∘ (L × id)` -/

/-- **A linear isometry of the parameter space**: if `f` on `V ⊕ E` satisfies `PFCore V U f n`
on an open `U`, then `(p', x) ↦ f(L p', x)` on `V' ⊕ E` satisfies `PFCore` with the same
index. -/
theorem PFCore.p1ccrReparam {U : Set ((parDom V E) 0)} {f : (parDom V E) 0 → F 0} {n : ℤ}
    (h : PFCore V U f n) (hU : IsOpen U) :
    PFCore V' ((p1ccrRe L E 0) ⁻¹' U) (f ∘ p1ccrRe L E 0) n := by
  obtain ⟨hgs, h47, h423, h425, x₀, hx₀, hs₀, hn⟩ := h
  set P := GWMemoir.p1ccrRe L E with hPdef
  set Q := GWMemoir.p1ccrRe L.symm E with hQdef
  have hgs' : IsScSmooth (P 0 ⁻¹' U) (f ∘ P 0) := p1ccr_isScSmooth_re L hU hgs
  -- the linearizations
  have hFr : ∀ (x : (parDom V' E) 1) (hx : x ∈ (parDom V' E).lvlSet (P 0 ⁻¹' U) 1)
      (hs : x ∈ (parDom V' E).smoothLvl 1),
      IsScFredholm (derivOpAt hgs' hx hs) ∧ scIndex (derivOpAt hgs' hx hs) =
        scIndex (derivOpAt hgs ((p1ccr_mem_lvlSet_re L).1 hx)
          (p1ccr_mem_smoothLvl_re L hs)) := fun x hx hs =>
    p1ccr_isScFredholm_re L hU hgs hgs' hx hs _ _ (h423.1.1 _ _ _)
  -- a smooth point over `x₀`
  set x₀' : (parDom V' E) 1 := Q 1 x₀ with hx₀'d
  have hPx₀ : P 1 x₀' = x₀ := p1ccrRe_apply_symm L 1 x₀
  have hx₀' : x₀' ∈ (parDom V' E).lvlSet (P 0 ⁻¹' U) 1 := by
    rw [p1ccr_mem_lvlSet_re, hPx₀]; exact hx₀
  have hs₀' : x₀' ∈ (parDom V' E).smoothLvl 1 := by
    change (parDom V' E).toBase 1 (Q 1 x₀) ∈ (parDom V' E).smooth
    rw [Q.toBase_comm]
    exact Q.map_smooth hs₀
  refine ⟨hgs', ⟨hgs', fun m x hx hfx => ?_⟩, ⟨⟨fun x hx hs => (hFr x hx hs).1,
    fun x hx hs x' hx' hs' => ?_⟩, fun m => ?_, ?_⟩, ?_, x₀', hx₀', hs₀', ?_⟩
  · -- Proposition 4.7
    have hPx : P m x ∈ (parDom V E).lvlSet U m := (p1ccr_mem_lvlSet_re L).1 hx
    have hfx' : f ((parDom V E).toBase m (P m x)) ∈ range (F.toBase (m + 1)) := by
      rw [P.toBase_comm]; exact hfx
    obtain ⟨y, hy⟩ := h47.2 m (P m x) hPx hfx'
    refine ⟨Q (m + 1) y, ?_⟩
    rw [Q.toBase_comm, hy, ← Q.toBase_comm, hQdef, hPdef, p1ccrRe_symm_apply]
  · -- the index is constant
    rw [(hFr x hx hs).2, (hFr x' hx' hs').2, h423.1.2 _ _ _ _ ((p1ccr_mem_lvlSet_re L).1 hx')
      (p1ccr_mem_smoothLvl_re L hs')]
  · -- bullet (2)
    obtain ⟨r, hr, H2⟩ := h423.2.1 m
    refine ⟨r, hr, fun a ha har => ?_⟩
    have ha' : (parDom V E).toBase m (P m a) ∈ parA V E := by
      rw [P.toBase_comm]; exact p1ccrRe_mem_A L ha
    have har' : ‖(parDom V E).toBase m (P m a)‖ < r := by
      rw [P.toBase_comm, hPdef, p1ccrRe_norm]; exact har
    set ψ : (parDom V' E).levelSub (parH V' E) m →L[ℝ]
        (parDom V E).levelSub (parH V E) m :=
      ((P m).comp ((parDom V' E).levelSub (parH V' E) m).subtypeL).codRestrict _
        fun η => p1ccrRe_mem_levelSub_H L η.2 with hψ
    have e : (fun η : (parDom V' E).levelSub (parH V' E) m =>
        levelMap (f ∘ P 0) m (a + η)) =
        (fun η' : (parDom V E).levelSub (parH V E) m => levelMap f m (P m a + η')) ∘ ψ :=
      funext fun η => by
        rw [Function.comp_apply, nt_levelMap_comp_op, map_add]
        rfl
    rw [e]
    refine (H2 (P m a) ha' har').comp ψ.contDiff.contDiffOn fun η hη => ?_
    change P m a + P m η ∈ (parDom V E).lvlSet U m
    rw [← map_add]
    exact (p1ccr_mem_lvlSet_re L).1 hη
  · -- bullet (3)
    intro K' hK' hK'H hK's m p p₀ hh y z hp hp₀ hpt hhH hhb hD hy hz
    set K : Submodule ℝ ((parDom V E) 0) := K'.map (P 0 : _ →ₗ[ℝ] _) with hK
    have hKf : FiniteDimensional ℝ K := by rw [hK]; infer_instance
    have hKH : K ≤ parH V E := by
      rintro _ ⟨q, hq, rfl⟩
      exact p1ccrRe_mem_H L (hK'H hq)
    have hKs : K ≤ (parDom V E).smooth := by
      rintro _ ⟨q, hq, rfl⟩
      exact P.map_smooth (hK's hq)
    obtain ⟨M, hM⟩ := hhb
    obtain ⟨h₀, φ, hφ, hlim⟩ := h423.2.2 K hKf hKH hKs m (fun j => P (m + 1) (p j)) (P m p₀)
      (fun j => P m (hh j)) y z
      (fun j => by
        refine ⟨?_, (p1ccr_mem_lvlSet_re L).1 (hp j).2⟩
        rw [P.toBase_comm]
        obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1 (hp j).1
        rw [← huw, map_add]
        exact Submodule.mem_sup.2 ⟨P 0 u, p1ccrRe_mem_A L hu, P 0 w, ⟨w, hw, rfl⟩, rfl⟩)
      (by rw [P.toBase_comm]; exact hp₀)
      (by
        have e : (fun j => (parDom V E).incl m (P (m + 1) (p j))) =
            fun j => P m ((parDom V' E).incl m (p j)) := funext fun j => P.incl_comm m _
        rw [e]
        exact ((P m).continuous.tendsto p₀).comp hpt)
      (fun j => p1ccrRe_mem_levelSub_H L (hhH j))
      ⟨M, fun j => by rw [hPdef, p1ccrRe_norm]; exact hM j⟩
      (fun j => by
        rw [← p1ccr_levelDeriv_re L hU hgs' hgs (hp j).2]
        exact hD j)
      hy hz
    refine ⟨Q m h₀, φ, hφ, ?_⟩
    have e : hh ∘ φ = fun j => Q m (P m (hh (φ j))) :=
      funext fun j => (p1ccrRe_symm_apply L m _).symm
    rw [e]
    exact ((Q m).continuous.tendsto h₀).comp hlim
  · -- Proposition 4.25
    intro m lam hlam
    obtain ⟨r, hr, H5⟩ := h425 m lam hlam
    refine ⟨r, hr, fun a ha har haU η hη hηr haηU v hv => ?_⟩
    rw [p1ccr_levelDeriv_re L hU hgs' hgs haU, p1ccr_levelDeriv_re L hU hgs' hgs haηU, map_add]
    refine (H5 (P (m + 1) a) (by rw [P.toBase_comm]; exact p1ccrRe_mem_A L ha)
      (by rw [P.toBase_comm, hPdef, p1ccrRe_norm]; exact har)
      ((p1ccr_mem_lvlSet_re L).1 haU) (P (m + 1) η) (p1ccrRe_mem_levelSub_H L hη)
      (by rw [P.incl_comm, hPdef, p1ccrRe_norm]; exact hηr)
      (by rw [← map_add]; exact (p1ccr_mem_lvlSet_re L).1 haηU) (P m v)
      (p1ccrRe_mem_levelSub_H L hv)).trans ?_
    rw [hPdef, p1ccrRe_norm]
  · -- the index
    rw [(hFr x₀' hx₀' hs₀').2, h423.1.2 _ _ _ x₀ hx₀ hs₀, hn]

/-! ## 4. The conclusions at the centre -/

section Concl

/-- The kernels of `T` and `T ∘ e`, `e` a linear equivalence, have the same dimension. -/
lemma p1ccr_finrank_ker_comp {X Y Z : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y]
    [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z] (T : Y →ₗ[ℝ] Z) (e : X ≃ₗ[ℝ] Y)
    (T' : X →ₗ[ℝ] Z) (h : ∀ q, T' q = T (e q)) :
    finrank ℝ (LinearMap.ker T') = finrank ℝ (LinearMap.ker T) := by
  have e' : T' = T ∘ₗ (e : X →ₗ[ℝ] Y) := LinearMap.ext h
  rw [e', LinearMap.ker_comp, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq]

variable (V) in
/-- **The conclusions of `GWMemoir.nt_main` for a section `f` on `V ⊕ E`**, with the index `n`,
the dimension `dk` of the kernel of the linearization at the centre and the kernel `K` of `D'`,
of dimension `dK`: `f(0) = 0`; Propositions 4.7, 4.8, 4.23, 4.25 with index `n` on `U`; at the
centre the linearization is sc-Fredholm of index `n`, onto, with kernel `V ⊕ K` of dimension
`dk`, vanishing on `V ⊕ 0` and on `0 ⊕ K`; near the centre every zero of `f` on `0 ⊕ E` is a
smooth point at which the linearization is onto with kernel of dimension `dk`.  For
`V = Fin T.k → ℂ` and `f = ntFill C hcap e` this is `GWMemoir.NTFinMain`
(`p1ccr_ntFinMain_iff`). -/
def P1CCRConcl (U : Set ((parDom V E) 0)) (f : (parDom V E) 0 → F 0) (K : Submodule ℝ (E 0))
    (n : ℤ) (dk dK : ℕ) (hx0 : (0 : (parDom V E) 1) ∈ (parDom V E).lvlSet U 1) : Prop :=
  f 0 = 0 ∧
  P1NCProps U f (parA V E) (parH V E) n ∧
  ∃ hgs : IsScSmooth U f,
    IsScFredholm (derivOpAt hgs hx0 (parDom V E).zero_mem_smoothLvl_one) ∧
    scIndex (derivOpAt hgs hx0 (parDom V E).zero_mem_smoothLvl_one) = n ∧
    (Surjective (derivOpAt hgs hx0 (parDom V E).zero_mem_smoothLvl_one 0) ∧
      LinearMap.ker (derivOpAt hgs hx0 (parDom V E).zero_mem_smoothLvl_one 0 :
          (parDom V E) 0 →ₗ[ℝ] F 0) = (⊤ : Submodule ℝ V).prod K ∧
      finrank ℝ (LinearMap.ker (derivOpAt hgs hx0 (parDom V E).zero_mem_smoothLvl_one 0 :
          (parDom V E) 0 →ₗ[ℝ] F 0)) = dk ∧
      finrank ℝ K = dK ∧
      (∀ v ∈ K, derivOpAt hgs hx0 (parDom V E).zero_mem_smoothLvl_one 0 ((0 : V), v) = 0) ∧
      ∀ a : V, derivOpAt hgs hx0 (parDom V E).zero_mem_smoothLvl_one 0 (a, 0) = 0) ∧
    ∃ ρ > 0, ∀ z : (parDom V E) 0, z ∈ U → z ∈ parH V E → ‖z‖ < ρ → f z = 0 →
      ∃ (x : (parDom V E) 1) (hx : x ∈ (parDom V E).lvlSet U 1)
        (hs : x ∈ (parDom V E).smoothLvl 1),
        (parDom V E).toBase 1 x = z ∧ Surjective (derivOpAt hgs hx hs 0) ∧
        finrank ℝ (LinearMap.ker (derivOpAt hgs hx hs 0 : (parDom V E) 0 →ₗ[ℝ] F 0)) = dk

variable {U : Set ((parDom V E) 0)} {f : (parDom V E) 0 → F 0}

lemma p1ccr_zero_mem_lvl_re (hx0 : (0 : (parDom V E) 1) ∈ (parDom V E).lvlSet U 1) :
    (0 : (parDom V' E) 1) ∈ (parDom V' E).lvlSet ((p1ccrRe L E 0) ⁻¹' U) 1 :=
  (p1ccr_mem_lvlSet_re L).2 (by rw [map_zero]; exact hx0)

/-- **The conclusions at the centre pass to `f ∘ (L × id)`**, `L : V' ≃ V` a linear isometry,
with the same index, the same kernel `K` of `D'` and the same dimensions. -/
theorem P1CCRConcl.reparam {K : Submodule ℝ (E 0)} {n : ℤ} {dk dK : ℕ}
    {hx0 : (0 : (parDom V E) 1) ∈ (parDom V E).lvlSet U 1} (h : P1CCRConcl V U f K n dk dK hx0)
    (hU : IsOpen U) :
    P1CCRConcl V' ((p1ccrRe L E 0) ⁻¹' U) (f ∘ p1ccrRe L E 0) K n dk dK
      (p1ccr_zero_mem_lvl_re L hx0) := by
  obtain ⟨hf0, hprops, hgs, -, -, ⟨hsurj, hker, hdk, hdK, hKv, hflat⟩, ρ, hρ, hz⟩ := h
  set P := p1ccrRe L E with hPdef
  set Q := p1ccrRe L.symm E with hQdef
  have h0U : (0 : (parDom V E) 0) ∈ U := by
    have h1 := hx0
    rw [ScBanach.mem_lvlSet, map_zero] at h1
    exact h1
  have h0U' : (0 : (parDom V' E) 0) ∈ P 0 ⁻¹' U := by
    rw [mem_preimage, map_zero]; exact h0U
  have hprops' := ((hprops.toPFCore h0U).p1ccrReparam L hU).props (p1ccr_isOpen_re L hU) h0U'
  have hgs' : IsScSmooth (P 0 ⁻¹' U) (f ∘ P 0) := p1ccr_isScSmooth_re L hU hgs
  have hx0' := p1ccr_zero_mem_lvl_re L hx0
  have hD : ∀ q, derivOpAt hgs' hx0' (parDom V' E).zero_mem_smoothLvl_one 0 q =
      derivOpAt hgs hx0 (parDom V E).zero_mem_smoothLvl_one 0 (P 0 q) := fun q =>
    p1ccr_derivOpAt_re' L hU hgs hgs' hx0' _ (map_zero (P 1)) hx0 _ q
  obtain ⟨_, -, -, -, -, hix⟩ := id hprops'
  refine ⟨?_, hprops', hgs', (hix 0 hx0' _).1, (hix 0 hx0' _).2,
    ⟨fun y => ?_, ?_, ?_, hdK, fun v hv => ?_, fun a => ?_⟩, ρ, hρ, ?_⟩
  · change f (P 0 0) = 0
    rw [map_zero]; exact hf0
  · obtain ⟨q, hq⟩ := hsurj y
    exact ⟨Q 0 q, by rw [hD, hPdef, hQdef, p1ccrRe_apply_symm]; exact hq⟩
  · ext q
    have hq := SetLike.ext_iff.1 hker (P 0 q)
    rw [LinearMap.mem_ker, Submodule.mem_prod] at hq ⊢
    change derivOpAt hgs' hx0' _ 0 q = 0 ↔ _
    rw [hD]
    refine hq.trans ?_
    exact ⟨fun h => ⟨Submodule.mem_top, h.2⟩, fun h => ⟨Submodule.mem_top, h.2⟩⟩
  · rw [← hdk]
    exact p1ccr_finrank_ker_comp _ (p1ccrReEquiv L E 0).toLinearEquiv _ hD
  · rw [hD]
    have e : P 0 ((0 : V'), v) = ((0 : V), v) := Prod.ext (map_zero L) rfl
    rw [e]; exact hKv v hv
  · rw [hD]; exact hflat (L a)
  · intro z hzU hzH hzρ hfz
    obtain ⟨x, hx, hs, hxz, hxs, hxk⟩ := hz (P 0 z) hzU (p1ccrRe_mem_H L hzH)
      (by rw [hPdef, p1ccrRe_norm]; exact hzρ) hfz
    have hPx' : P 1 (Q 1 x) = x := p1ccrRe_apply_symm L 1 x
    have hx' : Q 1 x ∈ (parDom V' E).lvlSet (P 0 ⁻¹' U) 1 :=
      (p1ccr_mem_lvlSet_re L).2 (by rw [hPx']; exact hx)
    have hs' : Q 1 x ∈ (parDom V' E).smoothLvl 1 := by
      change (parDom V' E).toBase 1 (Q 1 x) ∈ (parDom V' E).smooth
      rw [Q.toBase_comm]
      exact Q.map_smooth hs
    have hDx : ∀ q, derivOpAt hgs' hx' hs' 0 q = derivOpAt hgs hx hs 0 (P 0 q) := fun q =>
      p1ccr_derivOpAt_re' L hU hgs hgs' hx' hs' hPx' hx hs q
    refine ⟨Q 1 x, hx', hs', ?_, fun y => ?_, ?_⟩
    · rw [Q.toBase_comm, hxz, hQdef, hPdef, p1ccrRe_symm_apply]
    · obtain ⟨q, hq⟩ := hxs y
      exact ⟨Q 0 q, by rw [hDx, hPdef, hQdef, p1ccrRe_apply_symm]; exact hq⟩
    · rw [← hxk]
      exact p1ccr_finrank_ker_comp _ (p1ccrReEquiv L E 0).toLinearEquiv _ hDx

end Concl

end GWMemoir
