import GWMemoir.NTPatchAbs

/-!
# A trivial factor of the parameter space

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Propositions 4.7, 4.23 and
4.25.  A filled section `f` on `V ⊕ E` which satisfies `PFCore V U f n` gives a filled section on
`(Λ × V) ⊕ E` that does not depend on `λ ∈ Λ`, `Λ` finite-dimensional (a factor of moduli that
does not enter the section).  It satisfies `PFCore (Λ × V)` with the index `n + dim Λ`.

## Main results

* `parPr Λ V E`: the projection `(λ, p, x) ↦ (p, x)` as an sc-operator;
* `nt_scDeriv_pr`, `nt_levelDeriv_pr`: the derivatives of `f ∘ pr` are those of `f` composed
  with `pr`;
* `nt_isScFredholm_pr`: a linearization `L ∘ pr` is sc-Fredholm of index `ind L + dim Λ`;
* **`PFCore.addTrivial`**: `PFCore V U f n → PFCore (Λ × V) (pr⁻¹ U) (f ∘ pr) (n + dim Λ)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Topology ContDiff
open Set Function Filter Module Topology
open Polyfold

noncomputable section

namespace GWMemoir

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {E F : ScBanach}

/-! ## 1. The projection -/

/-- An sc-operator commutes with the level maps of the shifted scales. -/
lemma nt_op_shift_toBase {X Y : ScBanach} (T : ScOperator X Y) (m : ℕ) (x : X (m + 1)) :
    T 1 (X.shift.toBase m x) = Y.shift.toBase m (T (m + 1) x) := by
  apply Y.toBase_injective 1
  rw [T.toBase_comm, ← X.shift_toBase, ← Y.shift_toBase, T.toBase_comm]

/-- `levelMap (f ∘ T) = levelMap f ∘ T` for an sc-operator `T`. -/
lemma nt_levelMap_comp_op {X : ScBanach} (T : ScOperator X E) (f : E 0 → F 0) (m : ℕ)
    (z : X m) : levelMap (f ∘ T 0) m z = levelMap f m (T m z) := by
  simp only [levelMap, Function.comp_apply, T.toBase_comm]

/-- **The projection** `(λ, p, x) ↦ (p, x)` from `(Λ × V) ⊕ E` to `V ⊕ E`. -/
def parPr (Λ V : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (E : ScBanach) : ScOperator (parDom (Λ × V) E) (parDom V E) where
  lvl m := (ContinuousLinearMap.snd ℝ Λ V).prodMap (ContinuousLinearMap.id ℝ (E m))
  incl_comm _ _ := rfl

lemma parPr_apply (m : ℕ) (z : (parDom (Λ × V) E) m) : parPr Λ V E m z = (z.1.2, z.2) := rfl

lemma parPr_norm_le (m : ℕ) (z : (parDom (Λ × V) E) m) : ‖parPr Λ V E m z‖ ≤ ‖z‖ := by
  rw [parPr_apply, Prod.norm_def, Prod.norm_def, Prod.norm_def]
  exact max_le_max (le_max_right _ _) le_rfl

lemma parPr_mem_A {q : (parDom (Λ × V) E) 0} (hq : q ∈ parA (Λ × V) E) :
    parPr Λ V E 0 q ∈ parA V E :=
  Submodule.mem_prod.2 ⟨Submodule.mem_top, (Submodule.mem_prod.1 hq).2⟩

lemma parPr_mem_H {q : (parDom (Λ × V) E) 0} (hq : q ∈ parH (Λ × V) E) :
    parPr Λ V E 0 q ∈ parH V E := by
  refine Submodule.mem_prod.2 ⟨(Submodule.mem_bot ℝ).2 ?_, Submodule.mem_top⟩
  rw [parPr_apply, (Submodule.mem_bot ℝ).1 (Submodule.mem_prod.1 hq).1]
  rfl

lemma parPr_mem_levelSub_H {m : ℕ} {q : (parDom (Λ × V) E) m}
    (hq : q ∈ (parDom (Λ × V) E).levelSub (parH (Λ × V) E) m) :
    parPr Λ V E m q ∈ (parDom V E).levelSub (parH V E) m := by
  rw [ScBanach.mem_levelSub, (parPr Λ V E).toBase_comm]
  exact parPr_mem_H hq

/-- The lift `(p, x) ↦ (0, p, x)`. -/
def parLift (Λ : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
    (m : ℕ) : (parDom V E) m →L[ℝ] (parDom (Λ × V) E) m :=
  (ContinuousLinearMap.inr ℝ Λ V).prodMap (ContinuousLinearMap.id ℝ (E m))

lemma parLift_parPr {m : ℕ} {q : (parDom (Λ × V) E) m}
    (hq : q ∈ (parDom (Λ × V) E).levelSub (parH (Λ × V) E) m) :
    parLift Λ m (parPr Λ V E m q) = q := by
  have h1 : q.1 = 0 := par_fst_eq_zero_of_mem_H hq
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  change (0 : Λ) = q.1.1
  rw [h1]
  rfl

/-- A point of `V ⊕ E` is smooth when its second component is. -/
lemma par_mem_smooth_of_snd {q : (parDom V E) 0} (hq : q.2 ∈ E.smooth) :
    q ∈ (parDom V E).smooth := by
  refine (ScScale.mem_smooth_iff _).2 fun m => ?_
  obtain ⟨y, hy⟩ := (ScScale.mem_smooth_iff _).1 hq m
  exact ⟨((q.1, y) : (parDom V E) m), by rw [parDom_toBase, hy]⟩

/-! ## 2. The derivatives of `f ∘ pr` -/

section Deriv

variable {U : Set ((parDom V E) 0)} {f : (parDom V E) 0 → F 0} (hU : IsOpen U)
  (hgs : IsScSmooth U f)

local notation "P" => parPr Λ V E
local notation "U'" => (parPr Λ V E 0) ⁻¹' U

include hU in
lemma nt_isOpen_pr : IsOpen U' := hU.preimage (P 0).continuous

lemma nt_mem_lvlSet_pr {m : ℕ} {x : (parDom (Λ × V) E) m} :
    x ∈ (parDom (Λ × V) E).lvlSet U' m ↔ P m x ∈ (parDom V E).lvlSet U m := by
  rw [ScBanach.mem_lvlSet, ScBanach.mem_lvlSet, (parPr Λ V E).toBase_comm]; rfl

lemma nt_mem_smoothLvl_pr {x : (parDom (Λ × V) E) 1} (hs : x ∈ (parDom (Λ × V) E).smoothLvl 1) :
    P 1 x ∈ (parDom V E).smoothLvl 1 := by
  change (parDom V E).toBase 1 (P 1 x) ∈ (parDom V E).smooth
  rw [(parPr Λ V E).toBase_comm]
  exact (parPr Λ V E).map_smooth hs

include hU hgs in
lemma nt_isScSmooth_pr : IsScSmooth U' (f ∘ P 0) :=
  hgs.comp (relOpen_of_isOpen (nt_isOpen_pr hU)).isScDomain
    (relOpen_of_isOpen hU).isScDomain
    ((parPr Λ V E).isScSmooth (relOpen_of_isOpen (nt_isOpen_pr hU)).isScDomain)
    (fun _ hx => hx)

include hU in
/-- **The derivative of `f ∘ pr`**: `D(f ∘ pr)(x) = Df(pr x) ∘ pr`. -/
theorem nt_scDeriv_pr (hgs' : IsScSmooth U' (f ∘ P 0)) (hgs : IsScSmooth U f)
    {x : (parDom (Λ × V) E) 1} (hx : x ∈ (parDom (Λ × V) E).lvlSet U' 1) :
    scDeriv U' (f ∘ P 0) x = (scDeriv U f (P 1 x)).comp (P 0) := by
  refine p1ncd_scDeriv_eq (nt_isOpen_pr hU) hgs'.isSc1 hx ?_
  have h1 := (p1ncd_hasFDerivAt hU hgs.isSc1 (nt_mem_lvlSet_pr.1 hx)).comp x (P 1).hasFDerivAt
  have e1 : (f ∘ (parDom V E).toBase 1) ∘ P 1 = (f ∘ P 0) ∘ (parDom (Λ × V) E).toBase 1 :=
    funext fun y => by simp only [Function.comp_apply, (parPr Λ V E).toBase_comm]
  have e2 : ((scDeriv U f (P 1 x)).comp ((parDom V E).toBase 1)).comp (P 1) =
      ((scDeriv U f (P 1 x)).comp (P 0)).comp ((parDom (Λ × V) E).toBase 1) :=
    ContinuousLinearMap.ext fun y => by
      simp only [ContinuousLinearMap.comp_apply, (parPr Λ V E).toBase_comm]
  rw [e1, e2] at h1
  exact h1

include hU in
/-- **The level operators of `f ∘ pr`**: `D(f ∘ pr)(x) h = Df(pr x)(pr h)` on level `m`. -/
theorem nt_levelDeriv_pr (hgs' : IsScSmooth U' (f ∘ P 0)) (hgs : IsScSmooth U f) {m : ℕ}
    {x : (parDom (Λ × V) E) (m + 1)} (hx : x ∈ (parDom (Λ × V) E).lvlSet U' (m + 1))
    (v : (parDom (Λ × V) E) m) :
    levelDeriv (scDeriv U' (f ∘ P 0)) m x v = levelDeriv (scDeriv U f) m (P (m + 1) x) (P m v) := by
  have hPx : P (m + 1) x ∈ (parDom V E).lvlSet U (m + 1) := nt_mem_lvlSet_pr.1 hx
  apply F.toBase_injective m
  rw [hgs'.isSc1.isSc1With_scDeriv.toBase_levelDeriv hx,
    hgs.isSc1.isSc1With_scDeriv.toBase_levelDeriv hPx,
    nt_scDeriv_pr hU hgs' hgs ((parDom (Λ × V) E).mem_lvlSet_shift_toBase.2 hx),
    ContinuousLinearMap.comp_apply, nt_op_shift_toBase, (parPr Λ V E).toBase_comm]

include hU in
/-- **The linearization of `f ∘ pr`**: if the linearization `L` of `f` at `pr x` is sc-Fredholm,
then that of `f ∘ pr` at `x` is sc-Fredholm of index `ind L + dim Λ`. -/
theorem nt_isScFredholm_pr (hgs' : IsScSmooth U' (f ∘ P 0)) {x : (parDom (Λ × V) E) 1}
    (hx : x ∈ (parDom (Λ × V) E).lvlSet U' 1) (hs : x ∈ (parDom (Λ × V) E).smoothLvl 1)
    (hPx : P 1 x ∈ (parDom V E).lvlSet U 1) (hPs : P 1 x ∈ (parDom V E).smoothLvl 1)
    (hT : IsScFredholm (derivOpAt hgs hPx hPs)) :
    IsScFredholm (derivOpAt hgs' hx hs) ∧
      scIndex (derivOpAt hgs' hx hs) = scIndex (derivOpAt hgs hPx hPs) + finrank ℝ Λ := by
  set L := derivOpAt hgs hPx hPs with hL
  set L' := derivOpAt hgs' hx hs with hL'
  have hL0 : L' 0 = (ContinuousLinearEquiv.refl ℝ (F 0) : F 0 →L[ℝ] F 0) ∘L
      ((L 0).comp (ContinuousLinearMap.snd ℝ Λ ((parDom V E) 0))) ∘L
      (ContinuousLinearEquiv.prodAssoc ℝ Λ V (E 0) :
        (parDom (Λ × V) E) 0 →L[ℝ] Λ × (parDom V E) 0) := by
    refine ContinuousLinearMap.ext fun p => ?_
    rw [hL', hL, derivOpAt_zero, derivOpAt_zero, nt_scDeriv_pr hU hgs' hgs hx]
    rfl
  obtain ⟨hF, hreg⟩ := isScFredholm_iff.1 hT
  obtain ⟨h1, h2⟩ := p1ncf_isFredholm_conj (par_isFredholm_comp_snd (V := Λ) _ hF)
    (ContinuousLinearEquiv.prodAssoc ℝ Λ V (E 0)) (ContinuousLinearEquiv.refl ℝ (F 0))
  refine ⟨isScFredholm_of_isRegularizing (by rw [hL0]; exact h1) fun m e he => ?_, ?_⟩
  · have he' : L 0 (P 0 e) ∈ range (F.toBase m) := by
      have : L' 0 e = L 0 (P 0 e) := by rw [hL0]; rfl
      rw [← this]; exact he
    obtain ⟨y, hy⟩ := hreg m (P 0 e) he'
    rw [parDom_toBase] at hy
    have hy1 : y.1 = e.1.2 := congrArg Prod.fst hy
    have hy2 : E.toBase m y.2 = e.2 := congrArg Prod.snd hy
    refine ⟨(((e.1.1, y.1), y.2) : (parDom (Λ × V) E) m), ?_⟩
    rw [parDom_toBase, hy1, hy2]
  · rw [scIndex_eq_fredholmIndex, scIndex_eq_fredholmIndex, hL0, h2,
      par_fredholmIndex_comp_snd _ hF]
    ring

end Deriv

/-! ## 3. The propositions for `f ∘ pr` -/

/-- **A trivial factor of the parameter space**: if `f` on `V ⊕ E` satisfies `PFCore V U f n`
on an open `U`, then `(λ, p, x) ↦ f(p, x)` on `(Λ × V) ⊕ E` satisfies `PFCore` with the index
`n + dim Λ`. -/
theorem PFCore.addTrivial (Λ : Type) [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    [FiniteDimensional ℝ Λ] {U : Set ((parDom V E) 0)} {f : (parDom V E) 0 → F 0} {n : ℤ}
    (h : PFCore V U f n) (hU : IsOpen U) :
    PFCore (Λ × V) ((parPr Λ V E 0) ⁻¹' U) (f ∘ parPr Λ V E 0) (n + finrank ℝ Λ) := by
  obtain ⟨hgs, h47, h423, h425, x₀, hx₀, hs₀, hn⟩ := h
  set P := parPr Λ V E with hPdef
  have hgs' : IsScSmooth (P 0 ⁻¹' U) (f ∘ P 0) := nt_isScSmooth_pr hU hgs
  -- the linearizations
  have hFr : ∀ (x : (parDom (Λ × V) E) 1) (hx : x ∈ (parDom (Λ × V) E).lvlSet (P 0 ⁻¹' U) 1)
      (hs : x ∈ (parDom (Λ × V) E).smoothLvl 1),
      IsScFredholm (derivOpAt hgs' hx hs) ∧ scIndex (derivOpAt hgs' hx hs) =
        scIndex (derivOpAt hgs (nt_mem_lvlSet_pr.1 hx) (nt_mem_smoothLvl_pr hs)) +
          finrank ℝ Λ := fun x hx hs =>
    nt_isScFredholm_pr hU hgs hgs' hx hs _ _ (h423.1.1 _ _ _)
  -- a smooth point over `x₀`
  set x₀' : (parDom (Λ × V) E) 1 := (((0 : Λ), x₀.1), x₀.2) with hx₀'d
  have hPx₀ : P 1 x₀' = x₀ := rfl
  have hx₀' : x₀' ∈ (parDom (Λ × V) E).lvlSet (P 0 ⁻¹' U) 1 := by
    rw [nt_mem_lvlSet_pr, hPx₀]; exact hx₀
  have hs₀' : x₀' ∈ (parDom (Λ × V) E).smoothLvl 1 := by
    change (parDom (Λ × V) E).toBase 1 x₀' ∈ (parDom (Λ × V) E).smooth
    refine par_mem_smooth_of_snd ?_
    have := par_snd_mem_smooth (E := E) (V := V) hs₀
    rw [parDom_toBase] at this ⊢
    exact this
  refine ⟨hgs', ⟨hgs', fun m x hx hfx => ?_⟩, ⟨⟨fun x hx hs => (hFr x hx hs).1,
    fun x hx hs x' hx' hs' => ?_⟩, fun m => ?_, ?_⟩, ?_, x₀', hx₀', hs₀', ?_⟩
  · -- Proposition 4.7
    have hPx : P m x ∈ (parDom V E).lvlSet U m := nt_mem_lvlSet_pr.1 hx
    have hfx' : f ((parDom V E).toBase m (P m x)) ∈ range (F.toBase (m + 1)) := by
      rw [P.toBase_comm]; exact hfx
    obtain ⟨y, hy⟩ := h47.2 m (P m x) hPx hfx'
    rw [parDom_toBase, parDom_toBase] at hy
    have hy1 : y.1 = x.1.2 := congrArg Prod.fst hy
    have hy2 : E.toBase (m + 1) y.2 = E.toBase m x.2 := congrArg Prod.snd hy
    refine ⟨(((x.1.1, y.1), y.2) : (parDom (Λ × V) E) (m + 1)), ?_⟩
    rw [parDom_toBase, parDom_toBase, hy1, hy2]
  · -- the index is constant
    rw [(hFr x hx hs).2, (hFr x' hx' hs').2, h423.1.2 _ _ _ _ (nt_mem_lvlSet_pr.1 hx')
      (nt_mem_smoothLvl_pr hs')]
  · -- bullet (2)
    obtain ⟨r, hr, H2⟩ := h423.2.1 m
    refine ⟨r, hr, fun a ha har => ?_⟩
    have ha' : (parDom V E).toBase m (P m a) ∈ parA V E := by
      rw [P.toBase_comm]; exact parPr_mem_A ha
    have har' : ‖(parDom V E).toBase m (P m a)‖ < r := by
      rw [P.toBase_comm]; exact (parPr_norm_le 0 _).trans_lt har
    set ψ : (parDom (Λ × V) E).levelSub (parH (Λ × V) E) m →L[ℝ]
        (parDom V E).levelSub (parH V E) m :=
      ((P m).comp ((parDom (Λ × V) E).levelSub (parH (Λ × V) E) m).subtypeL).codRestrict _
        fun η => parPr_mem_levelSub_H η.2 with hψ
    have e : (fun η : (parDom (Λ × V) E).levelSub (parH (Λ × V) E) m =>
        levelMap (f ∘ P 0) m (a + η)) =
        (fun η' : (parDom V E).levelSub (parH V E) m => levelMap f m (P m a + η')) ∘ ψ :=
      funext fun η => by
        rw [Function.comp_apply, nt_levelMap_comp_op, map_add]
        rfl
    rw [e]
    refine (H2 (P m a) ha' har').comp ψ.contDiff.contDiffOn fun η hη => ?_
    change P m a + P m η ∈ (parDom V E).lvlSet U m
    rw [← map_add]
    exact nt_mem_lvlSet_pr.1 hη
  · -- bullet (3)
    intro K' hK' hK'H hK's m p p₀ hh y z hp hp₀ hpt hhH hhb hD hy hz
    set K : Submodule ℝ ((parDom V E) 0) := K'.map (P 0 : _ →ₗ[ℝ] _) with hK
    have hKf : FiniteDimensional ℝ K := by rw [hK]; infer_instance
    have hKH : K ≤ parH V E := by
      rintro _ ⟨q, hq, rfl⟩
      exact parPr_mem_H (hK'H hq)
    have hKs : K ≤ (parDom V E).smooth := by
      rintro _ ⟨q, hq, rfl⟩
      exact P.map_smooth (hK's hq)
    obtain ⟨M, hM⟩ := hhb
    obtain ⟨h₀, φ, hφ, hlim⟩ := h423.2.2 K hKf hKH hKs m (fun j => P (m + 1) (p j)) (P m p₀)
      (fun j => P m (hh j)) y z
      (fun j => by
        refine ⟨?_, nt_mem_lvlSet_pr.1 (hp j).2⟩
        rw [P.toBase_comm]
        obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1 (hp j).1
        rw [← huw, map_add]
        exact Submodule.mem_sup.2 ⟨P 0 u, parPr_mem_A hu, P 0 w, ⟨w, hw, rfl⟩, rfl⟩)
      (by rw [P.toBase_comm]; exact hp₀)
      (by
        have e : (fun j => (parDom V E).incl m (P (m + 1) (p j))) =
            fun j => P m ((parDom (Λ × V) E).incl m (p j)) := funext fun j => P.incl_comm m _
        rw [e]
        exact ((P m).continuous.tendsto p₀).comp hpt)
      (fun j => parPr_mem_levelSub_H (hhH j))
      ⟨M, fun j => (parPr_norm_le m _).trans (hM j)⟩
      (fun j => by
        rw [← nt_levelDeriv_pr hU hgs' hgs (hp j).2]
        exact hD j)
      hy hz
    refine ⟨parLift Λ m h₀, φ, hφ, ?_⟩
    have e : hh ∘ φ = fun j => parLift Λ m (P m (hh (φ j))) :=
      funext fun j => (parLift_parPr (hhH (φ j))).symm
    rw [e]
    exact ((parLift Λ m).continuous.tendsto h₀).comp hlim
  · -- Proposition 4.25
    intro m lam hlam
    obtain ⟨r, hr, H5⟩ := h425 m lam hlam
    refine ⟨r, hr, fun a ha har haU η hη hηr haηU v hv => ?_⟩
    rw [nt_levelDeriv_pr hU hgs' hgs haU, nt_levelDeriv_pr hU hgs' hgs haηU, map_add]
    refine (H5 (P (m + 1) a) (by rw [P.toBase_comm]; exact parPr_mem_A ha)
      (by rw [P.toBase_comm]; exact (parPr_norm_le 0 _).trans_lt har)
      (nt_mem_lvlSet_pr.1 haU) (P (m + 1) η) (parPr_mem_levelSub_H hη)
      (by rw [P.incl_comm]; exact (parPr_norm_le m _).trans_lt hηr)
      (by rw [← map_add]; exact nt_mem_lvlSet_pr.1 haηU) (P m v)
      (parPr_mem_levelSub_H hv)).trans ?_
    exact mul_le_mul_of_nonneg_left (parPr_norm_le m v) hlam.le
  · -- the index
    rw [(hFr x₀' hx₀' hs₀').2, h423.1.2 _ _ _ x₀ hx₀ hs₀, hn]

end GWMemoir
