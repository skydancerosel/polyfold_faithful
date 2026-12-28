import SFT.Orientation.BlockKernel
import SFT.Orientation.CentreTrue

/-!
# Orientations of operators in triangular form

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 17 and §18.4.

The operator at a disjoint union `x ⊔ y` is `L (x, y) = (L₀ x, P x + D y)`, if the perturbation on the part `x` does not depend on `y`; `P` is compact.

* `IsTri.isIso`: if `L` and `L₀` are onto and the kernels are isomorphic under `(x, y) ↦ x`, then `D` is an isomorphism.
* **`IsTri.glue_sumRay_kerOr`**: for an isomorphism `D` the orientation `a ⊕ (1 ⊗ 1*)` of the sum `L₀ ⊕ D`, `a` a frame of `ker L₀`, is on `L` the frame of the lifts of `a`.
* **`even_of_common`**: four operators, at `x₁ ⊔ y`, `x₁`, `x₀ ⊔ y`, `x₀`, with the same second part `D` and with frames of the kernels which correspond to each other: the signs of the orientations relative to the frames satisfy the product rule. The orientation of `D` drops out.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module Polyfold Topology Filter Function SFT.Fredholm

noncomputable section

namespace SFT.Orientation

variable {E F Y H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- `L (x, y) = (L₀ x, P x + D y)` with `P` compact. -/
structure IsTri (L₀ : FredholmOp E F) (P : E →L[ℝ] H) (D : FredholmOp Y H) (L : FredholmOp (E × Y) (F × H)) : Prop where
  eq : ∀ x y, L.1 (x, y) = (L₀.1 x, P x + D.1 y)
  compact : IsCompactOperator P

section One

variable {L₀ : FredholmOp E F} {P : E →L[ℝ] H} {D : FredholmOp Y H} {L : FredholmOp (E × Y) (F × H)}

/-- The first component of an element of the kernel. -/
theorem IsTri.fst_mem (h : IsTri L₀ P D L) (v : Ker L) : L₀.1 v.1.1 = 0 := by
  have h1 : L.1 (v.1.1, v.1.2) = 0 := v.2
  rw [h.eq] at h1
  exact congrArg Prod.fst h1

/-- **The operator of the second part is an isomorphism**, if the kernels of `L` and `L₀` are isomorphic. -/
theorem IsTri.isIso (h : IsTri L₀ P D L) (hs : Surjective L.1) (hi : ∀ v : Ker L, v.1.1 = 0 → v = 0) (ho : ∀ x, L₀.1 x = 0 → ∃ v : Ker L, v.1.1 = x) : IsIso D := by
  constructor
  · intro y y' e
    have h1 : L.1 (0, y - y') = 0 := by rw [h.eq, map_zero, map_zero, map_sub, e, sub_self, add_zero]; rfl
    have h2 := congrArg (fun v : Ker L => v.1.2) (hi ⟨(0, y - y'), h1⟩ rfl)
    exact sub_eq_zero.1 h2
  · intro z
    obtain ⟨⟨x, y⟩, hxy⟩ := hs (0, z)
    rw [h.eq] at hxy
    obtain ⟨v, rfl⟩ := ho x (congrArg Prod.fst hxy)
    have h1 : L.1 (v.1.1, v.1.2) = 0 := v.2
    rw [h.eq] at h1
    have h2 : P v.1.1 + D.1 v.1.2 = 0 := congrArg Prod.snd h1
    have h3 : P v.1.1 + D.1 y = z := congrArg Prod.snd hxy
    exact ⟨y - v.1.2, by rw [map_sub, ← h3, ← add_sub_add_left_eq_sub _ _ (P v.1.1), h2, sub_zero]⟩

theorem IsTri.near (h : IsTri L₀ P D L) : Near (ContinuousLinearEquiv.refl ℝ (E × Y)) (ContinuousLinearEquiv.refl ℝ (F × H)) (prodOp L₀ D) L := by
  refine near_of_isCompact ?_
  have e : L.1 ∘L (ContinuousLinearEquiv.refl ℝ (E × Y) : (E × Y) →L[ℝ] (E × Y)) - (ContinuousLinearEquiv.refl ℝ (F × H) : (F × H) →L[ℝ] (F × H)) ∘L (prodOp L₀ D).1 = .inr ℝ F H ∘L P ∘L .fst ℝ E Y := ContinuousLinearMap.ext fun v => by
    change L.1 (v.1, v.2) - (L₀.1 v.1, D.1 v.2) = (0, P v.1)
    rw [h.eq]
    exact Prod.ext (sub_self _) (add_sub_cancel_right _ _)
  rw [e]
  exact (h.compact.comp_clm (.fst ℝ E Y)).clm_comp (.inr ℝ F H)

variable (hs₀ : Surjective L₀.1) (hD : IsIso D)

set_option maxHeartbeats 2000000 in
/-- **The frame of the kernel of a triangular operator**: the lifts of a frame of `ker L₀`. -/
theorem IsTri.glue_sumRay_kerOr (h : IsTri L₀ P D L) (hs : Surjective L.1) {n : ℕ} {a : Fin n → Ker L₀} (ha : LinearIndependent ℝ a) (hn : n = finrank ℝ (Ker L₀)) {b : Fin n → Ker L} (hb : LinearIndependent ℝ b) (hm : n = finrank ℝ (Ker L)) (e : ∀ i, (b i).1.1 = (a i).1) :
    glue h.near (sumRay (kerOr hs₀ ha hn) (unitOr hD)) = kerOr hs hb hm := by
  let N : (E × Y) →L[ℝ] (E × Y) := .inr ℝ E Y ∘L (hD.equiv.symm : H →L[ℝ] Y) ∘L P ∘L .fst ℝ E Y
  have hN : ∀ q, N (N q) = 0 := fun q => by
    change (0, hD.equiv.symm (P 0)) = (0 : E × Y)
    rw [map_zero, map_zero]; rfl
  have hc : IsCompactOperator N := ((h.compact.comp_clm (.fst ℝ E Y)).clm_comp (hD.equiv.symm : H →L[ℝ] Y)).clm_comp (.inr ℝ E Y)
  have hU : ∀ v, (prodOp L₀ D).1 (unip N hN v) = ContinuousLinearEquiv.refl ℝ (F × H) (L.1 v) := fun v => by
    change (L₀.1 (v.1 + 0), D.1 (v.2 + hD.equiv.symm (P v.1))) = L.1 (v.1, v.2)
    rw [h.eq, add_zero, map_add, hD.apply_symm, add_comm]
  have hp : Surjective (prodOp L₀ D).1 := surjective_sum hs₀ hD.2
  -- the frame `(a, 0)`
  let b₀ : Fin n → Ker (prodOp L₀ D) := fun i => ⟨((a i).1, 0), Prod.ext (a i).2 (map_zero D.1)⟩
  have hinj : Injective ((LinearMap.inl ℝ E Y).comp (Ker L₀).subtype) := fun x y e => Subtype.ext (congrArg Prod.fst e)
  have hb₀ : LinearIndependent ℝ b₀ := LinearIndependent.of_comp (Ker (prodOp L₀ D)).subtype (ha.map' _ (LinearMap.ker_eq_bot.2 hinj))
  have hm₀ : n = finrank ℝ (Ker (prodOp L₀ D)) := hm.trans (conjKerEquiv _ _ hU).finrank_eq
  have h1 := conjOr_kerOr (unip N hN) (ContinuousLinearEquiv.refl ℝ (F × H)) hU hs hp hb hm hb₀ hm₀ fun i => by
    have h2 : L.1 ((b i).1.1, (b i).1.2) = 0 := (b i).2
    rw [h.eq] at h2
    have h3 : D.1 ((b i).1.2 + hD.equiv.symm (P (b i).1.1)) = D.1 0 := by
      rw [map_add, hD.apply_symm, map_zero, add_comm]; exact congrArg Prod.snd h2
    refine Prod.ext ?_ (hD.1 h3).symm
    change (a i).1 = (b i).1.1 + 0
    rw [add_zero, e]
  rw [sumRay_kerOr_unitOr hs₀ hD ha hn hb₀ hm₀ fun _ => rfl, ← h1, ← glue_eq_conjOr (near_of_eq hU)]
  -- the composition is unipotent
  obtain ⟨k, hk⟩ := exists_glue_unip L hN hc
  refine glue_injective (near_of_eq hU) ?_
  rw [glue_glue _ (near_of_eq hU) (h.near.trans (near_of_eq hU))]
  obtain ⟨k', hk'⟩ := exists_glue_unip (prodOp L₀ D) hN hc
  exact (glue_congr _ k' (fun _ => rfl) (fun _ => rfl) _).trans (hk' _)

end One

/-! ## 2. Four operators -/

section Common

variable {E₁ F₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
  {L₁ : FredholmOp E₁ F₁} {P₁ : E₁ →L[ℝ] H} {L : FredholmOp (E₁ × Y) (F₁ × H)} {L₀ : FredholmOp E F} {P₀ : E →L[ℝ] H} {L₂ : FredholmOp (E × Y) (F × H)} {D : FredholmOp Y H}

theorem even_of_sgn_eq {T : FredholmOp E F} {i j : ℕ} {r : Or T} (h : sgn i r = sgn j r) : Even (i + j) := by
  by_contra h1
  obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.1 h1
  have h2 := congrArg (sgn j) h
  rw [sgn_sgn, sgn_sgn, sgn_of_even (Even.add_self j), add_comm j i, hk, add_comm, ← sgn_sgn, sgn_of_even (even_two_mul k)] at h2
  exact sgn_one_ne _ h2

set_option maxHeartbeats 2000000 in
/-- **The product rule for the signs.** `L` at `x₁ ⊔ y`, `L₁` at `x₁`, `L₂` at `x₀ ⊔ y`, `L₀` at `x₀`; the second part `D` with its orientation `q` is the same for `L` and `L₂`. -/
theorem even_of_common (h : IsTri L₁ P₁ D L) (h' : IsTri L₀ P₀ D L₂) (hs : Surjective L.1) (hs₁ : Surjective L₁.1) (hs₂ : Surjective L₂.1) (hs₀ : Surjective L₀.1) (hD : IsIso D) {n : ℕ}
    {a : Fin n → Ker L} (ha : LinearIndependent ℝ a) (hn : n = finrank ℝ (Ker L)) {a₁ : Fin n → Ker L₁} (ha₁ : LinearIndependent ℝ a₁) (hn₁ : n = finrank ℝ (Ker L₁)) {a₂ : Fin n → Ker L₂} (ha₂ : LinearIndependent ℝ a₂) (hn₂ : n = finrank ℝ (Ker L₂))
    {a₀ : Fin n → Ker L₀} (ha₀ : LinearIndependent ℝ a₀) (hn₀ : n = finrank ℝ (Ker L₀)) (e : ∀ i, (a i).1.1 = (a₁ i).1) (e' : ∀ i, (a₂ i).1.1 = (a₀ i).1)
    {o : Or L} {o₁ : Or L₁} {o₂ : Or L₂} {o₀ : Or L₀} {q : Or D} {j j₁ j₂ j₀ s s' : ℕ} (ho : o = sgn j (kerOr hs ha hn)) (ho₁ : o₁ = sgn j₁ (kerOr hs₁ ha₁ hn₁)) (ho₂ : o₂ = sgn j₂ (kerOr hs₂ ha₂ hn₂)) (ho₀ : o₀ = sgn j₀ (kerOr hs₀ ha₀ hn₀))
    (g : glue h.near (sumRay o₁ q) = sgn s o) (g' : glue h'.near (sumRay o₀ q) = sgn s' o₂) : Even ((j + s) + (j₁ + (j₂ + s') + j₀)) := by
  obtain ⟨k, hk⟩ : ∃ k, q = sgn k (unitOr hD) := ⟨_, eq_sgn_unitOr hD q⟩
  subst hk ho₁ ho₀ ho ho₂
  rw [sumRay_sgn_left, sumRay_sgn_right, sgn_sgn, glue_sgn, h.glue_sumRay_kerOr hs₁ hD hs ha₁ hn₁ ha hn e, sgn_sgn] at g
  rw [sumRay_sgn_left, sumRay_sgn_right, sgn_sgn, glue_sgn, h'.glue_sumRay_kerOr hs₀ hD hs₂ ha₀ hn₀ ha₂ hn₂ e', sgn_sgn] at g'
  have h1 := even_of_sgn_eq g
  have h2 := even_of_sgn_eq g'
  rw [Nat.even_add] at *
  simp only [Nat.even_add] at *
  tauto

end Common

end SFT.Orientation
