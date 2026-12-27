/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SFT.Perturbation.ProductPositionExt

/-!
# The parameters of a building put together from those of its lower and its upper part

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4 and 8.4.

Let `C₁` be the lower part (the floors `0, …, m`) and `C₂` the upper part (the floors `m + 1, …`) of `B`.

* `Halved`: this situation.
* **`Halved.joinG`**: from parameters `(r, a, ũ)` of `C₁` and of `C₂` the parameters of `B`, with `r_m = 0` at the interface between the two parts.
* **`Halved.resG_joinG₁`**, **`Halved.resG_joinG₂`**: the restrictions to the two parts are the given parameters; `Halved.continuous_joinG`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open BuildingDisks NodedSurface BuildingData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I I₁ I₂ : Type} [Finite I] [Finite I₁] [Finite I₂] {Y : I → NodalSurface 0} {Y₁ : I₁ → NodalSurface 0} {Y₂ : I₂ → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {C₁ : BuildingData H (NodedSurface.sigma Y₁)} {C₂ : BuildingData H (NodedSurface.sigma Y₂)}
  {e₁ : (NodedSurface.sigma Y₁).S → (NodedSurface.sigma Y).S} {e₂ : (NodedSurface.sigma Y₂).S → (NodedSurface.sigma Y).S}

/-! ## 1. One part -/

/-- **The restriction of a sum of extensions** from two disjoint parts. -/
theorem BuildingData.Agree.resZ_ext_add {l l' : ℕ} (hA₁ : BuildingData.Agree e₁ C₁ B l) (hA₂ : BuildingData.Agree e₂ C₂ B l') (hC₁ : C₁.IsBuilding 3 (δ.δ 0).δ) (hC₂ : C₂.IsBuilding 3 (δ.δ 0).δ) (hB : B.IsBuilding 3 (δ.δ 0).δ)
    (hR₁ : C₁.IsRestr B e₁) (hR₂ : C₂.IsRestr B e₂) (hd : Disjoint (range e₁) (range e₂)) {N : ℕ} (w₁ : (ZSp δ hC₁ N) 0) (w₂ : (ZSp δ hC₂ N) 0) :
    hR₁.resZ hC₁ hB 0 (hA₁.extZ hC₁ hB hR₁ N 0 w₁ + hA₂.extZ hC₂ hB hR₂ N 0 w₂) = w₁ := by
  refine ZSp.ext ?_ ?_
  · rw [IsRestr.resZ, ZSp.par_mk, par_add, Agree.par_extZ, Agree.par_extZ]
    refine PEnd.ext_par fun a => ⟨?_, ?_⟩
    · rw [IsRestr.cst_resPar, PEnd.cst_add', IsRestr.cst_extPar, IsRestr.cst_extPar, hR₁.pt_pEnd, PEnd.valAt_pt hC₁ hR₁.emb.injective, PEnd.valAt_off _ (disjoint_left.1 hd ⟨_, rfl⟩)]
      exact add_zero _
    · have h1 : a.phase (hR₁.resPar 0 (IsRestr.extPar B e₁ (ZSp.par w₁) + IsRestr.extPar B e₂ (ZSp.par w₂))) = (hR₁.pEnd a).phase (IsRestr.extPar B e₁ (ZSp.par w₁) + IsRestr.extPar B e₂ (ZSp.par w₂)) := by
        rcases a with z | z | z
        · rfl
        · simp only [IsRestr.resPar, PEnd.phase, Pi.zero_apply, Int.cast_zero, add_zero]
          rw [mul_div_cancel₀ _ (covOf_ne_zero _)]; ring
        · rfl
      rw [h1, PEnd.phase_add', IsRestr.phase_extPar, IsRestr.phase_extPar, hR₁.pt_pEnd, PEnd.valAt_pt hC₁ hR₁.emb.injective, PEnd.valAt_off _ (disjoint_left.1 hd ⟨_, rfl⟩)]
      exact add_zero _
  · rw [IsRestr.resZ, ZSp.rest_mk, rest_add, Agree.rest_extZ, Agree.rest_extZ]
    refine EndSystem.ev_injective fun y => ?_
    rw [hR₁.ev_compE, map_add, (hA₁.exists_extE hC₁ hB hR₁ N).choose_spec.1, (hA₂.exists_extE hC₂ hB hR₂ N).choose_spec.2 _ _ _ (disjoint_left.1 hd ⟨y, rfl⟩), add_zero]

/-! ## 2. The two parts -/

/-- **`C₁` is the lower and `C₂` the upper part of `B`.** -/
structure Halved (B : BuildingData H (NodedSurface.sigma Y)) (C₁ : BuildingData H (NodedSurface.sigma Y₁)) (C₂ : BuildingData H (NodedSurface.sigma Y₂))
    (e₁ : (NodedSurface.sigma Y₁).S → (NodedSurface.sigma Y).S) (e₂ : (NodedSurface.sigma Y₂).S → (NodedSurface.sigma Y).S) : Prop where
  low : BuildingData.Agree e₁ C₁ B 0
  upp : BuildingData.Agree e₂ C₂ B (C₁.top + 1)
  top : B.top = C₁.top + C₂.top + 1
  cover : ∀ x, (∃ y, e₁ y = x) ∨ ∃ y, e₂ y = x
  disj : Disjoint (range e₁) (range e₂)
  resL : C₁.IsRestr B e₁
  resU : C₂.IsRestr B e₂

namespace Halved

variable (h : Halved B C₁ C₂ e₁ e₂) (hC₁ : C₁.IsBuilding 3 (δ.δ 0).δ) (hC₂ : C₂.IsBuilding 3 (δ.δ 0).δ) (hB : B.IsBuilding 3 (δ.δ 0).δ) {N : ℕ}
include h

theorem topL : C₁.top + 0 ≤ B.top := by have := h.top; omega

theorem topU : C₂.top + (C₁.top + 1) ≤ B.top := by have := h.top; omega

/-- The parameters `r`. -/
def joinR (r₁ : Fin C₁.top → ℝ) (r₂ : Fin C₂.top → ℝ) (m : Fin B.top) : ℝ :=
  if h₁ : (m : ℕ) < C₁.top then r₁ ⟨m, h₁⟩ else if h₂ : C₁.top < (m : ℕ) then r₂ ⟨m - (C₁.top + 1), by have := h.top; have := m.2; omega⟩ else 0

/-- **The parameters of `B`** from those of the two parts. -/
def joinG (x₁ : (GSp δ hC₁ N) 0) (x₂ : (GSp δ hC₂ N) 0) : (GSp δ hB N) 0 :=
  (h.joinR x₁.1 x₂.1, h.low.extA x₁.2.1 + h.upp.extA x₂.2.1, h.low.extZ hC₁ hB h.resL N 0 x₁.2.2 + h.upp.extZ hC₂ hB h.resU N 0 x₂.2.2)

theorem resG_joinG₁ (x₁ : (GSp δ hC₁ N) 0) (x₂ : (GSp δ hC₂ N) 0) : h.low.resG hC₁ hB h.topL h.resL (h.joinG hC₁ hC₂ hB x₁ x₂) = x₁ := by
  refine Prod.ext (funext fun m => ?_) (Prod.ext (funext fun p => ?_) (h.low.resZ_ext_add h.upp hC₁ hC₂ hB h.resL h.resU h.disj _ _))
  · change h.joinR x₁.1 x₂.1 _ = _
    rw [joinR, dif_pos (show ((m : ℕ) + 0) < C₁.top by omega)]; rfl
  · change h.low.extA x₁.2.1 (h.low.resNode p) + h.upp.extA x₂.2.1 (h.low.resNode p) = _
    rw [h.low.extA_resNode]
    obtain ⟨x, hx⟩ : ∃ x, x ∈ p.1 := by obtain ⟨⟨x, y⟩, hp⟩ := p; exact ⟨x, Sym2.mem_mk_left _ _⟩
    rw [h.upp.extA_eq_zero _ (Sym2.mem_map.2 ⟨x, hx, rfl⟩) (disjoint_left.1 h.disj ⟨x, rfl⟩), add_zero]

theorem resG_joinG₂ (x₁ : (GSp δ hC₁ N) 0) (x₂ : (GSp δ hC₂ N) 0) : h.upp.resG hC₂ hB h.topU h.resU (h.joinG hC₁ hC₂ hB x₁ x₂) = x₂ := by
  refine Prod.ext (funext fun m => ?_) (Prod.ext (funext fun p => ?_) ?_)
  · change h.joinR x₁.1 x₂.1 _ = _
    rw [joinR, dif_neg (show ¬ ((m : ℕ) + (C₁.top + 1)) < C₁.top by omega), dif_pos (show C₁.top < ((m : ℕ) + (C₁.top + 1)) by omega)]
    exact congrArg x₂.1 (Fin.ext (by simp))
  · change h.low.extA x₁.2.1 (h.upp.resNode p) + h.upp.extA x₂.2.1 (h.upp.resNode p) = _
    rw [h.upp.extA_resNode]
    obtain ⟨x, hx⟩ : ∃ x, x ∈ p.1 := by obtain ⟨⟨x, y⟩, hp⟩ := p; exact ⟨x, Sym2.mem_mk_left _ _⟩
    rw [h.low.extA_eq_zero _ (Sym2.mem_map.2 ⟨x, hx, rfl⟩) (disjoint_right.1 h.disj ⟨x, rfl⟩), zero_add]
  · change h.resU.resZ hC₂ hB 0 (_ + _) = _
    rw [add_comm]
    exact h.upp.resZ_ext_add h.low hC₂ hC₁ hB h.resU h.resL h.disj.symm _ _

/-- The two parts are not glued. -/
theorem uncutL (x₁ : (GSp δ hC₁ N) 0) (x₂ : (GSp δ hC₂ N) 0) : BuildingData.Agree.Uncut C₁ 0 (h.joinG hC₁ hC₂ hB x₁ x₂).1 := fun m hm => by
  have hm' : (m : ℕ) = C₁.top := by omega
  change h.joinR _ _ m = 0
  rw [joinR, dif_neg (by omega), dif_neg (by omega)]

theorem uncutU (x₁ : (GSp δ hC₁ N) 0) (x₂ : (GSp δ hC₂ N) 0) : BuildingData.Agree.Uncut C₂ (C₁.top + 1) (h.joinG hC₁ hC₂ hB x₁ x₂).1 := fun m hm => by
  have hm' : (m : ℕ) = C₁.top := by have := h.top; have := m.2; omega
  change h.joinR _ _ m = 0
  rw [joinR, dif_neg (by omega), dif_neg (by omega)]

theorem joinG_nonneg {x₁ : (GSp δ hC₁ N) 0} {x₂ : (GSp δ hC₂ N) 0} (h₁ : ∀ m, 0 ≤ x₁.1 m) (h₂ : ∀ m, 0 ≤ x₂.1 m) (m : Fin B.top) : 0 ≤ (h.joinG hC₁ hC₂ hB x₁ x₂).1 m := by
  change 0 ≤ h.joinR _ _ m
  rw [joinR]
  split_ifs
  exacts [h₁ _, h₂ _, le_rfl]

theorem joinG_zero (v₁ : (ZSp δ hC₁ N) 0) (v₂ : (ZSp δ hC₂ N) 0) : h.joinG hC₁ hC₂ hB (0, 0, v₁) (0, 0, v₂) = (0, 0, h.low.extZ hC₁ hB h.resL N 0 v₁ + h.upp.extZ hC₂ hB h.resU N 0 v₂) := by
  refine Prod.ext (funext fun m => ?_) (Prod.ext ?_ rfl)
  · change h.joinR 0 0 m = 0
    rw [joinR]; split_ifs <;> rfl
  · change h.low.extA 0 + h.upp.extA 0 = 0
    rw [map_zero, map_zero, add_zero]

theorem continuous_joinG : Continuous fun q : (GSp δ hC₁ N) 0 × (GSp δ hC₂ N) 0 => h.joinG hC₁ hC₂ hB q.1 q.2 := by
  refine Continuous.prodMk (continuous_pi fun m => ?_) (Continuous.prodMk ?_ ?_)
  · change Continuous fun q : (GSp δ hC₁ N) 0 × (GSp δ hC₂ N) 0 => h.joinR q.1.1 q.2.1 m
    unfold joinR
    split_ifs
    · exact (continuous_apply _).comp (continuous_fst.comp continuous_fst)
    · exact (continuous_apply _).comp (continuous_fst.comp continuous_snd)
    · exact continuous_const
  · exact ((LinearMap.continuous_of_finiteDimensional h.low.extA).comp (continuous_fst.comp (continuous_snd.comp continuous_fst))).add
      ((LinearMap.continuous_of_finiteDimensional h.upp.extA).comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  · exact (((h.low.extZ hC₁ hB h.resL N) 0).continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_fst))).add
      (((h.upp.extZ hC₂ hB h.resU N) 0).continuous.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))

end Halved

end SFT
