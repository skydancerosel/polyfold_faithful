import SFT.Orientation.JoinedFloors

/-!
# The gluing maps of two floors from the gluing map at the building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §6.4–6.6.

`orient_joined` uses three gluing maps: `M` for the linearization at the building, `P` for the two floors with variations and constraints, and `Q` for the two floors without them. The map `P` is not a further datum. It is determined by `M`, by the derivative `(a, g)` of the transition of the charts and by `Θ`: on the slices it is `M`, the common shift goes to the shift, and the shift of the upper floor goes to a vector `v` which raises the level.

* `IsConstrained.exists_of_kernel`: the entries `β` in the columns exist if the maps agree on the sections without variations and with equal constants.
* **`exists_isColumn`**: the map for the two floors from the map `M` at the building.
* `IsGluing`: the relations between `M`, `Q`, `(a, g)`, `Θ` which have to be proved: the variation of a glued section depends only on the variations and on the differences of the constants at the interface (`var_slice`, `var_shift`, `var_upper`), the constraints (`con`, `onto`), the levels, and the comparison of `M` and `Q` (`agree`, `target`, `path`).
* **`IsGluing.exists_joined`**: then `P`, `β` exist with `IsConstrained` and `IsColumn`.
* **`IsGluing.orient`**: the orientation at the building.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

/-! ## 1. Constraints -/

section Constraint

variable {E F E₁ F₁ G H G₀ H₀ X X' V V' N N' K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N'] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
variable {T : FredholmOp E F} {M : FredholmOp E₁ F₁} {S : FredholmOp G H} {Φ : FredholmOp G₀ H₀} {J : E ≃L[ℝ] (K × E₁)} {J' : F ≃L[ℝ] (PUnit.{1} × F₁)} {A₀ : E₁ ≃L[ℝ] (G × G₀)} {Γ₀ : F₁ ≃L[ℝ] (H × H₀)}
  {e : (V × E) →L[ℝ] N} {e' : (V' × G) →L[ℝ] N'} {c : ConstraintCut e X} {c' : ConstraintCut e' X'} {B : V →L[ℝ] F} {B' : V' →L[ℝ] H} {A' : X ≃L[ℝ] (X' × G₀)} {Γ' : F ≃L[ℝ] (H × H₀)}

/-- **The entries in the columns.** Let the constraints be onto on the sections with variation `0` and difference `0` of the constants. If the variation of a glued section is `δ` of the variation and of the difference, and if the two gluing maps agree on the sections for which both are `0`, then there is `β` as in `IsConstrained`. -/
theorem IsConstrained.exists_of_kernel {Q : PathNear A₀ Γ₀ M (prodOp S Φ)} {P : PathNear A' Γ' (c.op B T) (prodOp (c'.op B' S) Φ)} {δ : (V × K) ≃L[ℝ] V'} {δN : N ≃L[ℝ] N'}
    (onto : ∀ n, ∃ m : E₁, e (0, J.symm (0, m)) = n) (var : ∀ x, (c'.incl (A' x).1).1 = δ ((c.incl x).1, (J (c.incl x).2).1)) (con : ∀ m, e' (0, (A₀ m).1) = δN (e (0, J.symm (0, m))))
    (agree : ∀ x, (c.incl x).1 = 0 → (J (c.incl x).2).1 = 0 → ((c'.incl (A' x).1).2, (A' x).2) = A₀ (J (c.incl x).2).2) (target : ∀ f, Γ' f = Γ₀ (J' f).2)
    (path : ∀ t, IsCompactOperator fun x : X => (P.path t).1 x - J'.symm (PUnit.unit, (Q.path t).1 (J (c.incl x).2).2)) : ∃ β, IsConstrained c c' B B' J J' Q P δ δN β := by
  -- the variation and the difference
  let p : X →L[ℝ] (V × K) := ((ContinuousLinearMap.fst ℝ V E).prod (ContinuousLinearMap.fst ℝ K E₁ ∘L (J : E →L[ℝ] (K × E₁)) ∘L ContinuousLinearMap.snd ℝ V E)) ∘L c.incl
  have hp : ∀ x, p x = ((c.incl x).1, (J (c.incl x).2).1) := fun _ => rfl
  have ho : Function.Surjective p := fun w => by
    obtain ⟨m, hm⟩ := onto (e (w.1, J.symm (w.2, 0)))
    have h0 : e ((w.1, J.symm (w.2, 0)) - (0, J.symm (0, m))) = 0 := by rw [map_sub, hm, sub_self]
    refine ⟨(c.toE ((w.1, J.symm (w.2, 0)) - (0, J.symm (0, m)))).2, ?_⟩
    rw [hp, c.incl_snd h0]
    refine Prod.ext (sub_zero _) ?_
    change (J (J.symm (w.2, 0) - J.symm (0, m))).1 = w.2
    rw [map_sub, J.apply_symm_apply, J.apply_symm_apply]; exact sub_zero _
  obtain ⟨ρ, hρ⟩ := (p : X →ₗ[ℝ] (V × K)).exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 ho)
  have hρ' : ∀ w, p (ρ w) = w := fun w => LinearMap.congr_fun hρ w
  -- the difference of the two maps
  let R : X →L[ℝ] (G × G₀) := ((ContinuousLinearMap.snd ℝ V' G ∘L c'.incl).prodMap (ContinuousLinearMap.id ℝ G₀)) ∘L (A' : X →L[ℝ] (X' × G₀)) - (A₀ : E₁ →L[ℝ] (G × G₀)) ∘L ContinuousLinearMap.snd ℝ K E₁ ∘L (J : E →L[ℝ] (K × E₁)) ∘L ContinuousLinearMap.snd ℝ V E ∘L c.incl
  have hR : ∀ x, R x = ((c'.incl (A' x).1).2, (A' x).2) - A₀ (J (c.incl x).2).2 := fun _ => rfl
  let β : (V × K) →L[ℝ] (G × G₀) := R ∘L LinearMap.toContinuousLinearMap ρ
  have hβ : ∀ w, β w = R (ρ w) := fun _ => rfl
  have h1 : ∀ x, β (p x) = R x := fun x => by
    have h2 : p (x - ρ (p x)) = 0 := by rw [map_sub, hρ', sub_self]
    have h3 : R (x - ρ (p x)) = 0 := by rw [hR, agree _ (congrArg Prod.fst h2) (congrArg Prod.snd h2), sub_self]
    rw [hβ, ← sub_eq_zero, ← map_sub, ← neg_sub, map_neg, h3, neg_zero]
  have h4 : ∀ x, ((c'.incl (A' x).1).2, (A' x).2) = A₀ (J (c.incl x).2).2 + β ((c.incl x).1, (J (c.incl x).2).1) := fun x => by rw [← hp, h1, hR, add_sub_cancel]
  refine ⟨β, fun v y => ?_, fun x => Prod.ext (var x) (congrArg Prod.fst (h4 x)), fun x => congrArg Prod.snd (h4 x), target, path⟩
  let x := ρ (v, (J y).1)
  have x1 : ((c.incl x).1, (J (c.incl x).2).1) = (v, (J y).1) := hρ' _
  have x2 : J (y - (c.incl x).2) = (0, (J y).2 - (J (c.incl x).2).2) := by rw [map_sub]; exact Prod.ext (sub_eq_zero.2 (congrArg Prod.snd x1).symm) rfl
  have x3 : (v, y) = c.incl x + (0, J.symm (0, (J y).2 - (J (c.incl x).2).2)) := by
    rw [← x2, J.symm_apply_apply]; exact Prod.ext ((congrArg Prod.fst x1).symm.trans (add_zero _).symm) (add_sub_cancel _ _).symm
  have x4 : (δ (v, (J y).1), (A₀ (J y).2).1 + (β (v, (J y).1)).1) = c'.incl (A' x).1 + (0, (A₀ ((J y).2 - (J (c.incl x).2).2)).1) := by
    refine Prod.ext ?_ ?_
    · change δ (v, (J y).1) = (c'.incl (A' x).1).1 + 0
      rw [add_zero, var, x1]
    · change (A₀ (J y).2).1 + (β (v, (J y).1)).1 = (c'.incl (A' x).1).2 + (A₀ ((J y).2 - (J (c.incl x).2).2)).1
      rw [show (c'.incl (A' x).1).2 = _ from congrArg Prod.fst (h4 x), x1, map_sub, Prod.fst_add, Prod.fst_sub]; abel
  rw [x4, map_add, c'.e_incl, zero_add, con, x3, map_add, c.e_incl, zero_add]

end Constraint

/-! ## 2. The columns -/

section Column

variable {X₂ X₁ L₂ L₁ F₂ F₁ E F X L H G₀ H₀ : Type*} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]
variable {D₂ : FredholmOp X₂ F₂} {D₁ : FredholmOp X₁ F₁} {T : FredholmOp E F} {D : FredholmOp X H} {Φ : FredholmOp G₀ H₀} {s₂ : ShiftSplit D₂ ℝ L₂} {s₁ : ShiftSplit D₁ ℝ L₁} {d : ShiftSplit D ℝ L}
  {s : E ≃L[ℝ] (ℝ × (L₂ × L₁))} {sF : F ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))} {A : E ≃L[ℝ] (L × G₀)} {Γ : F ≃L[ℝ] (H × H₀)} {A' : (X₂ × X₁) ≃L[ℝ] (X × G₀)} {Γ' : (F₂ × F₁) ≃L[ℝ] (H × H₀)}

/-- `IsColumn` depends only on the values of the maps and of the operators. -/
theorem IsColumn.congr {A'' : (X₂ × X₁) ≃L[ℝ] (X × G₀)} {Γ'' : (F₂ × F₁) ≃L[ℝ] (H × H₀)} {M : PathNear A Γ T (prodOp d.op Φ)} {N : PathNear A' Γ' (prodOp D₂ D₁) (prodOp D Φ)} {N' : PathNear A'' Γ'' (prodOp D₂ D₁) (prodOp D Φ)} {lev : X →L[ℝ] ℝ} (h : IsColumn s₂ s₁ d s sF M N lev)
    (hA : ∀ x, A'' x = A' x) (hΓ : ∀ f, Γ'' f = Γ' f) (hp : ∀ t x, (N'.path t).1 x = (N.path t).1 x) : IsColumn s₂ s₁ d s sF M N' lev := by
  refine ⟨fun f => (hΓ _).trans (h.target f), fun t => (hA _).trans (h.shift t), fun y => (hA _).trans (h.slice y), h.lev_slice, h.lev_shift, by rw [hA]; exact h.lev_upper, h.lev_param, fun t => ?_⟩
  refine (congrArg IsCompactOperator (funext fun y => ?_)).mp (h.path t)
  rw [hp]

/-- `(τ, (l, z)) ↦ (τ + l, z)`: the shift and the slice at the glued surface. -/
theorem near_reassemble (d : ShiftSplit D ℝ L) (Φ : FredholmOp G₀ H₀) : Near ((ContinuousLinearEquiv.prodAssoc ℝ ℝ L G₀).symm.trans (d.toE.symm.prodCongr (ContinuousLinearEquiv.refl ℝ G₀))) ((ContinuousLinearEquiv.prodAssoc ℝ PUnit.{1} H H₀).symm.trans ((punitE H).symm.prodCongr (ContinuousLinearEquiv.refl ℝ H₀)))
    (prodOp (zK ℝ) (prodOp d.op Φ)) (prodOp D Φ) := (near_assoc_symm _ _ _).trans (d.near.symm.sum (near_id Φ))

/-- **The gluing map for the two floors from the one at the building.** `M` is the gluing map at the building, `v` the image of the shift of the upper floor. If the slices do not change the level and the parameter `h` and `v` raise it, there is a gluing map `N` for the two floors which belongs to `M`, and `N` is given by `M` on the slices, by the shift and by `v`. -/
theorem exists_isColumn (n : Near s sF T (prodOp (zK ℝ) (prodOp s₂.op s₁.op))) (M : PathNear A Γ T (prodOp d.op Φ)) {lev : X →L[ℝ] ℝ} (lev_slice : ∀ y : L₂ × L₁, lev (d.incl (A (s.symm (0, y))).1) = 0) (lev_shift : lev (d.shift 1) = 0) (lev_param : 0 < lev (d.incl (A (s.symm (1, 0))).1))
    (v : X × G₀) (lev_upper : 0 < lev v.1) :
    ∃ (A' : (X₂ × X₁) ≃L[ℝ] (X × G₀)) (Γ' : (F₂ × F₁) ≃L[ℝ] (H × H₀)) (N : PathNear A' Γ' (prodOp D₂ D₁) (prodOp D Φ)), IsColumn s₂ s₁ d s sF M N lev ∧
      (∀ a b y, A' (s₂.shift a + s₂.incl y.1, s₁.shift b + s₁.incl y.2) = (d.shift b, 0) + (a - b) • v + (d.incl (A (s.symm (0, y))).1, (A (s.symm (0, y))).2)) ∧ ∀ f, Γ' f = Γ (sF.symm (PUnit.unit, f)) := by
  -- `v` in the coordinates at the building
  let w := s (A.symm ((d.toE v.1).2, v.2))
  have hw : A (s.symm w) = ((d.toE v.1).2, v.2) := by rw [s.symm_apply_apply, A.apply_symm_apply]
  have h1 : v = (d.shift (d.toE v.1).1, 0) + (d.incl (A (s.symm w)).1, (A (s.symm w)).2) := by rw [hw]; exact Prod.ext (d.shift_add_incl v.1).symm (zero_add _).symm
  have h2 : A (s.symm w) = w.1 • A (s.symm (1, 0)) + A (s.symm (0, w.2)) := by
    rw [← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 2
    exact Prod.ext (by simp) (by simp)
  have a2 : ∀ r, d.shift r = r • d.shift 1 := fun r => by rw [← map_smul, smul_eq_mul, mul_one]
  have h3 : lev v.1 = w.1 * lev (d.incl (A (s.symm (1, 0))).1) := by
    have a1 : lev v.1 = lev (d.shift (d.toE v.1).1 + d.incl (A (s.symm w)).1) := congrArg lev (congrArg Prod.fst h1)
    rw [a1, map_add, a2, map_smul, lev_shift, smul_zero, zero_add, h2]
    change lev (d.incl (w.1 • (A (s.symm (1, 0))).1 + (A (s.symm (0, w.2))).1)) = _
    rw [map_add, map_add, lev_slice, add_zero, map_smul, map_smul, smul_eq_mul]
  have hδ : 0 < w.1 := (pos_iff_pos_of_mul_pos (h3 ▸ lev_upper)).2 lev_param
  obtain ⟨B, C, k, hB, hC, -⟩ := exists_near_column n hδ (d.toE v.1).1 w.2 (rayOfNeZero ℝ _ (stdVec_ne_zero (zK ℝ))) (rayOfNeZero ℝ _ (stdVec_ne_zero D₂)) (rayOfNeZero ℝ _ (stdVec_ne_zero D₁))
  let N := ((M.addLeft (zK ℝ)).before k).after (near_reassemble d Φ)
  let A' := (B.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr A)).trans ((ContinuousLinearEquiv.prodAssoc ℝ ℝ L G₀).symm.trans (d.toE.symm.prodCongr (ContinuousLinearEquiv.refl ℝ G₀)))
  let Γ' := (C.trans ((ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr Γ)).trans ((ContinuousLinearEquiv.prodAssoc ℝ PUnit.{1} H H₀).symm.trans ((punitE H).symm.prodCongr (ContinuousLinearEquiv.refl ℝ H₀)))
  have e1 : ∀ r l, d.toE.symm (r, l) = d.shift r + d.incl l := fun r l => by
    change _ = d.toE.symm (r, 0) + d.toE.symm (0, l)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have hA' : ∀ x, A' x = (d.shift (B x).1 + d.incl (A (B x).2).1, (A (B x).2).2) := fun x => Prod.ext (e1 _ _) rfl
  have hΓ' : ∀ f, Γ' f = Γ (sF.symm (PUnit.unit, f)) := fun f => by
    change Γ (C f).2 = _
    rw [hC]
  have hp : ∀ t x, (N.path t).1 x = (sF ((M.path t).1 (B x).2)).2 := fun t x => by
    have h5 := conjOp_spec B.symm C.symm (prodOp (zK ℝ) (M.path t)) (B x)
    rw [B.symm_apply_apply] at h5
    refine h5.trans (C.injective ?_)
    rw [C.apply_symm_apply, hC]
    exact Prod.ext rfl (sF.symm_apply_apply ((M.path t).1 (B x).2)).symm
  have hf : ∀ a b y, A' (s₂.shift a + s₂.incl y.1, s₁.shift b + s₁.incl y.2) = (d.shift b, 0) + (a - b) • v + (d.incl (A (s.symm (0, y))).1, (A (s.symm (0, y))).2) := fun a b y => by
    have h6 : A (s.symm (w.1 * (a - b), y + (a - b) • w.2)) = (a - b) • A (s.symm w) + A (s.symm (0, y)) := by
      rw [← map_smul, ← map_smul, ← map_add, ← map_add]
      congr 2
      refine Prod.ext ?_ (add_comm _ _)
      change w.1 * (a - b) = (a - b) * w.1 + 0; ring
    rw [hA', hB, h6]
    conv_rhs => rw [h1]
    refine Prod.ext ?_ ?_
    · change d.shift (b + (d.toE v.1).1 * (a - b)) + d.incl ((a - b) • (A (s.symm w)).1 + (A (s.symm (0, y))).1) = d.shift b + (a - b) • (d.shift (d.toE v.1).1 + d.incl (A (s.symm w)).1) + d.incl (A (s.symm (0, y))).1
      rw [map_add, map_add, map_smul, smul_add, mul_comm, ← smul_eq_mul, map_smul]; abel
    · change (a - b) • (A (s.symm w)).2 + (A (s.symm (0, y))).2 = 0 + (a - b) • (0 + (A (s.symm w)).2) + (A (s.symm (0, y))).2
      rw [zero_add, zero_add]
  have hs : ∀ y : L₂ × L₁, B (s₂.incl y.1, s₁.incl y.2) = (0, s.symm (0, y)) := fun y => by
    have h7 := hB 0 0 y
    rw [map_zero, map_zero, zero_add, zero_add, sub_self, mul_zero, mul_zero, add_zero, zero_smul, add_zero] at h7
    exact h7
  refine ⟨A', Γ', N, ⟨fun f => ?_, fun t => ?_, fun y => ?_, lev_slice, lev_shift, ?_, lev_param, fun t => ?_⟩, hf, hΓ'⟩
  · rw [hΓ']; exact congrArg Γ (sF.symm_apply_apply f)
  · have h8 := hf t t 0
    rw [sub_self, zero_smul, add_zero] at h8
    change A' (s₂.shift t + s₂.incl 0, s₁.shift t + s₁.incl 0) = (d.shift t, 0) + (d.incl (A (s.symm 0)).1, (A (s.symm 0)).2) at h8
    rw [map_zero, map_zero, map_zero, map_zero, add_zero, add_zero] at h8
    exact h8.trans (Prod.ext (by change d.shift t + d.incl 0 = _; rw [map_zero, add_zero]) (add_zero _))
  · rw [hA', hs]
    exact Prod.ext (by change d.shift 0 + _ = _; rw [map_zero, zero_add]) rfl
  · have h9 := hf 1 0 0
    change A' (s₂.shift 1 + s₂.incl 0, s₁.shift 0 + s₁.incl 0) = (d.shift 0, 0) + ((1 : ℝ) - 0) • v + (d.incl (A (s.symm 0)).1, (A (s.symm 0)).2) at h9
    have h10 : A' (s₂.shift 1, 0) = v := by
      rw [map_zero, map_zero, map_zero, map_zero, map_zero, map_zero, sub_zero, one_smul, add_zero, add_zero] at h9
      exact h9.trans (Prod.ext (by change 0 + v.1 + d.incl 0 = _; rw [map_zero, add_zero, zero_add]) (by change 0 + v.2 + 0 = _; rw [add_zero, zero_add]))
    rw [h10]; exact lev_upper
  · refine (congrArg IsCompactOperator (funext fun y => ?_)).mp (isCompactOperator_zero (M₁ := L₂ × L₁) (M₂ := F₂ × F₁))
    rw [hp, hs]; exact (sub_self _).symm

end Column

/-! ## 3. The data at a building with two floors -/

section Data

variable {E₂ E₁ K F₂ F₁ V₂ V₁ N₂ N₁ X₂ X₁ L₂ L₁ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁]
  [NormedAddCommGroup N₂] [NormedSpace ℝ N₂] [FiniteDimensional ℝ N₂] [NormedAddCommGroup N₁] [NormedSpace ℝ N₁] [FiniteDimensional ℝ N₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
variable {E F G H G₀ H₀ V' N' X' X L R R' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup N'] [NormedSpace ℝ N'] [FiniteDimensional ℝ N']
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X'] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R] [NormedAddCommGroup R'] [NormedSpace ℝ R'] [CompleteSpace R']
variable {T₂ : FredholmOp (E₂ × K) F₂} {T₁ : FredholmOp (E₁ × K) F₁} {e₂ : (V₂ × (E₂ × K)) →L[ℝ] N₂} {e₁ : (V₁ × (E₁ × K)) →L[ℝ] N₁} {c₂ : ConstraintCut e₂ X₂} {c₁ : ConstraintCut e₁ X₁} {B₂ : V₂ →L[ℝ] F₂} {B₁ : V₁ →L[ℝ] F₁}
  {T : FredholmOp E F} {s : E ≃L[ℝ] (ℝ × (L₂ × L₁))} {sF : F ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))} {S : FredholmOp G H} {Φ : FredholmOp G₀ H₀} {e' : (V' × G) →L[ℝ] N'} {c' : ConstraintCut e' X'} {B' : V' →L[ℝ] H} {D : FredholmOp X H} {Df : FredholmOp R R'}
  {A₀ : ((E₁ × E₂) × K) ≃L[ℝ] (G × G₀)} {Γ₀ : (F₁ × F₂) ≃L[ℝ] (H × H₀)} {A : E ≃L[ℝ] (R × G₀)} {Γ : F ≃L[ℝ] (R' × H₀)} {Θ : X' ≃L[ℝ] X} {a : R ≃L[ℝ] L} {g : R' ≃L[ℝ] H} {δ : ((V₂ × V₁) × K) ≃L[ℝ] V'} {δN : (N₂ × N₁) ≃L[ℝ] N'} {lev : X →L[ℝ] ℝ} {v : X × G₀}

/-- The gluing map at the building on the slices, in the variables of the operator `D` at the glued surface. -/
def sliceGlue (d : ShiftSplit D ℝ L) (s : E ≃L[ℝ] (ℝ × (L₂ × L₁))) (A : E ≃L[ℝ] (R × G₀)) (a : R ≃L[ℝ] L) (y : L₂ × L₁) : X × G₀ := (d.incl (a (A (s.symm (0, y))).1), (A (s.symm (0, y))).2)

/-- **The relations of the gluing maps at a building with two floors.** `M` is the gluing of the linearization at the building, `Q` the one of the two floors without variations and constraints, `(a, g)` the derivative of the transition of the charts, `Θ` removes constraints at the glued surface; `v` is the glued shift of the upper floor. -/
structure IsGluing (s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂) (s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁) (d : ShiftSplit D ℝ L) (s : E ≃L[ℝ] (ℝ × (L₂ × L₁))) (sF : F ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))) (c' : ConstraintCut e' X') (M : PathNear A Γ T (prodOp Df Φ)) (Q : PathNear A₀ Γ₀ (matchOp T₁ T₂) (prodOp S Φ))
    (Θ : X' ≃L[ℝ] X) (a : R ≃L[ℝ] L) (g : R' ≃L[ℝ] H) (δ : ((V₂ × V₁) × K) ≃L[ℝ] V') (δN : (N₂ × N₁) ≃L[ℝ] N') (lev : X →L[ℝ] ℝ) (v : X × G₀) : Prop where
  /-- The variation at the glued surface is `δ` of the variations and of the difference of the constants: on the slices, -/
  var_slice : ∀ y : L₂ × L₁, (c'.incl (Θ.symm (sliceGlue d s A a y).1)).1 = δ (((c₂.incl (s₂.incl y.1)).1, (c₁.incl (s₁.incl y.2)).1), (c₂.incl (s₂.incl y.1)).2.2 - (c₁.incl (s₁.incl y.2)).2.2)
  /-- on the common shift, -/
  var_shift : (c'.incl (Θ.symm (d.shift 1))).1 = δ (((c₂.incl (s₂.shift 1)).1, (c₁.incl (s₁.shift 1)).1), (c₂.incl (s₂.shift 1)).2.2 - (c₁.incl (s₁.shift 1)).2.2)
  /-- and on the shift of the upper floor. -/
  var_upper : (c'.incl (Θ.symm v.1)).1 = δ (((c₂.incl (s₂.shift 1)).1, 0), (c₂.incl (s₂.shift 1)).2.2)
  /-- The constraints on the glued sections without variations. -/
  con : ∀ m : (E₁ × E₂) × K, e' (0, (A₀ m).1) = δN (e₂ (0, (m.1.2, m.2)), e₁ (0, (m.1.1, m.2)))
  /-- These constraints are onto on the sections with equal constants. -/
  onto : ∀ (n₂ : N₂) (n₁ : N₁), ∃ m : (E₁ × E₂) × K, e₂ (0, (m.1.2, m.2)) = n₂ ∧ e₁ (0, (m.1.1, m.2)) = n₁
  lev_slice : ∀ y : L₂ × L₁, lev (sliceGlue d s A a y).1 = 0
  lev_shift : lev (d.shift 1) = 0
  lev_upper : 0 < lev v.1
  lev_param : 0 < lev (d.incl (a (A (s.symm (1, 0))).1))
  /-- `M` and `Q` agree on the sections without variations and with equal constants. -/
  agree : ∀ (t₂ t₁ : ℝ) (y : L₂ × L₁), (c₂.incl (s₂.shift t₂ + s₂.incl y.1)).1 = 0 → (c₁.incl (s₁.shift t₁ + s₁.incl y.2)).1 = 0 → (c₂.incl (s₂.shift t₂ + s₂.incl y.1)).2.2 = (c₁.incl (s₁.shift t₁ + s₁.incl y.2)).2.2 →
    ((c'.incl (Θ.symm ((d.shift t₁, 0) + (t₂ - t₁) • v + sliceGlue d s A a y).1)).2, ((d.shift t₁, 0) + (t₂ - t₁) • v + sliceGlue d s A a y).2) = A₀ (((c₁.incl (s₁.shift t₁ + s₁.incl y.2)).2.1, (c₂.incl (s₂.shift t₂ + s₂.incl y.1)).2.1), (c₁.incl (s₁.shift t₁ + s₁.incl y.2)).2.2)
  /-- The maps of the values. -/
  target : ∀ f, (g (Γ (sF.symm (PUnit.unit, f))).1, (Γ (sF.symm (PUnit.unit, f))).2) = Γ₀ (f.2, f.1)
  /-- The operators along the two paths agree on the slices up to compact operators. -/
  path : ∀ t, IsCompactOperator fun y : L₂ × L₁ => (sF ((M.path t).1 (s.symm (0, y)))).2 - ((stackValE F₁ F₂).symm (PUnit.unit, (Q.path t).1 (((c₁.incl (s₁.incl y.2)).2.1, (c₂.incl (s₂.incl y.1)).2.1), (c₁.incl (s₁.incl y.2)).2.2)))

variable {s₂ : ShiftSplit (c₂.op B₂ T₂) ℝ L₂} {s₁ : ShiftSplit (c₁.op B₁ T₁) ℝ L₁} {d : ShiftSplit D ℝ L} {M : PathNear A Γ T (prodOp Df Φ)} {Q : PathNear A₀ Γ₀ (matchOp T₁ T₂) (prodOp S Φ)}

/-- **The gluing map for the two floors with variations and constraints** exists and has the relations to `Q` and to `M` which are used in `orient_joined`. -/
theorem IsGluing.exists_joined (h : IsGluing s₂ s₁ d s sF c' M Q Θ a g δ δN lev v) (n : Near s sF T (prodOp (zK ℝ) (prodOp s₂.op s₁.op))) (hΘ : Near Θ (ContinuousLinearEquiv.refl ℝ H) (c'.op B' S) D) (ha : Near a g Df d.op) :
    ∃ (A' : (X₂ × X₁) ≃L[ℝ] (X' × G₀)) (Γ' : (F₂ × F₁) ≃L[ℝ] (H × H₀)) (P : PathNear A' Γ' ((c₂.sum c₁).op (B₂.prodMap B₁) (prodOp T₂ T₁)) (prodOp (c'.op B' S) Φ)) (β : ((V₂ × V₁) × K) →L[ℝ] (G × G₀)),
      IsConstrained (c₂.sum c₁) c' (B₂.prodMap B₁) B' (stackDiffE E₁ E₂ K 0) (stackValE F₁ F₂) Q P δ δN β ∧ IsColumn s₂ s₁ d s sF (M.after (ha.sum (near_id Φ))) ((P.before (near_sum_op c₂ c₁ B₂ B₁)).after (hΘ.sum (near_id Φ))) lev := by
  obtain ⟨A₁, Γ₁, N, hc, hA, hΓ⟩ := exists_isColumn n (M.after (ha.sum (near_id Φ))) h.lev_slice h.lev_shift h.lev_param v h.lev_upper
  let P := (N.before (near_sum_op c₂ c₁ B₂ B₁).symm).after (hΘ.symm.sum (near_id Φ))
  have hA' : ∀ x, ((ContinuousLinearEquiv.refl ℝ (X₂ × X₁)).symm.trans A₁).trans (Θ.symm.prodCongr (ContinuousLinearEquiv.refl ℝ G₀)) x = (Θ.symm (A₁ x).1, (A₁ x).2) := fun _ => rfl
  have hp : ∀ t x, (P.path t).1 x = (N.path t).1 x := fun t x => conjOp_spec (ContinuousLinearEquiv.refl ℝ (X₂ × X₁)).symm.symm (ContinuousLinearEquiv.refl ℝ (F₂ × F₁)).symm.symm (N.path t) x
  have hx : ∀ x : X₂ × X₁, ∃ (t₂ t₁ : ℝ) (y : L₂ × L₁), x = (s₂.shift t₂ + s₂.incl y.1, s₁.shift t₁ + s₁.incl y.2) := fun x => ⟨(s₂.toE x.1).1, (s₁.toE x.2).1, ((s₂.toE x.1).2, (s₁.toE x.2).2), Prod.ext (s₂.shift_add_incl _).symm (s₁.shift_add_incl _).symm⟩
  have ht : ∀ f, Γ₁ f = Γ₀ (f.2, f.1) := fun f => (hΓ f).trans (h.target f)
  -- the variations
  let p₂ : X₂ →L[ℝ] (V₂ × K) := (ContinuousLinearMap.id ℝ V₂).prodMap (ContinuousLinearMap.snd ℝ E₂ K) ∘L c₂.incl
  let p₁ : X₁ →L[ℝ] (V₁ × K) := (ContinuousLinearMap.id ℝ V₁).prodMap (ContinuousLinearMap.snd ℝ E₁ K) ∘L c₁.incl
  let U : (X₂ × X₁) →L[ℝ] V' := (δ : ((V₂ × V₁) × K) →L[ℝ] V') ∘L (((ContinuousLinearMap.fst ℝ V₂ K ∘L p₂).prodMap (ContinuousLinearMap.fst ℝ V₁ K ∘L p₁)).prod (ContinuousLinearMap.snd ℝ V₂ K ∘L p₂ ∘L ContinuousLinearMap.fst ℝ X₂ X₁ - ContinuousLinearMap.snd ℝ V₁ K ∘L p₁ ∘L ContinuousLinearMap.snd ℝ X₂ X₁))
  have hU : ∀ x, U x = δ (((c₂.incl x.1).1, (c₁.incl x.2).1), (c₂.incl x.1).2.2 - (c₁.incl x.2).2.2) := fun _ => rfl
  let W : (X × G₀) →L[ℝ] V' := ContinuousLinearMap.fst ℝ V' G ∘L c'.incl ∘L (Θ.symm : X →L[ℝ] X') ∘L ContinuousLinearMap.fst ℝ X G₀
  have hW : ∀ z, W z = (c'.incl (Θ.symm z.1)).1 := fun _ => rfl
  have var : ∀ x, W (A₁ x) = U x := fun x => by
    obtain ⟨t₂, t₁, y, rfl⟩ := hx x
    have b1 : W (d.shift t₁, 0) = t₁ • U (s₂.shift 1, s₁.shift 1) := by
      rw [show ((d.shift t₁, 0) : X × G₀) = t₁ • (d.shift 1, 0) from Prod.ext (by change _ = t₁ • d.shift 1; rw [← map_smul, smul_eq_mul, mul_one]) (smul_zero _).symm, map_smul]
      exact congrArg _ h.var_shift
    have b2 : W v = U (s₂.shift 1, 0) := by
      refine h.var_upper.trans ?_
      rw [hU]
      change _ = δ (((c₂.incl (s₂.shift 1)).1, (c₁.incl 0).1), (c₂.incl (s₂.shift 1)).2.2 - (c₁.incl 0).2.2)
      rw [map_zero]; exact congrArg δ (Prod.ext rfl (sub_zero _).symm)
    have b3 : ((s₂.shift t₂ + s₂.incl y.1, s₁.shift t₁ + s₁.incl y.2) : X₂ × X₁) = t₁ • (s₂.shift 1, s₁.shift 1) + (t₂ - t₁) • (s₂.shift 1, 0) + (s₂.incl y.1, s₁.incl y.2) := by
      refine Prod.ext ?_ ?_
      · change _ = t₁ • s₂.shift 1 + (t₂ - t₁) • s₂.shift 1 + s₂.incl y.1
        rw [← add_smul, add_sub_cancel, ← map_smul, smul_eq_mul, mul_one]
      · change _ = t₁ • s₁.shift 1 + (t₂ - t₁) • (0 : X₁) + s₁.incl y.2
        rw [smul_zero, add_zero, ← map_smul, smul_eq_mul, mul_one]
    rw [hA, map_add, map_add, b1, map_smul, b2, b3, map_add, map_add, map_smul, map_smul]
    exact congrArg _ (h.var_slice y)
  -- the constraints
  have key : ∃ β, IsConstrained (c₂.sum c₁) c' (B₂.prodMap B₁) B' (stackDiffE E₁ E₂ K 0) (stackValE F₁ F₂) Q P δ δN β := by
    have q : ∀ m : (E₁ × E₂) × K, sumConstraint e₂ e₁ (0, (stackDiffE E₁ E₂ K 0).symm (0, m)) = (e₂ (0, (m.1.2, m.2)), e₁ (0, (m.1.1, m.2))) := fun m => by
      have q1 : (stackDiffE E₁ E₂ K 0).symm (0, m) = ((m.1.2, m.2), (m.1.1, m.2)) := (stackDiffE E₁ E₂ K 0).injective (by
        rw [ContinuousLinearEquiv.apply_symm_apply, stackDiffE_apply, sub_self, smul_zero, add_zero])
      rw [q1]; rfl
    have j : ∀ x : X₂ × X₁, stackDiffE E₁ E₂ K 0 ((c₂.sum c₁).incl x).2 = ((c₂.incl x.1).2.2 - (c₁.incl x.2).2.2, (((c₁.incl x.2).2.1, (c₂.incl x.1).2.1), (c₁.incl x.2).2.2)) := fun x => by
      rw [stackDiffE_apply, zero_smul, add_zero]; rfl
    refine IsConstrained.exists_of_kernel (fun k => ?_) (fun x => ?_) (fun m => ?_) (fun x h1 h2 => ?_) ht fun t => ?_
    · obtain ⟨m, m1, m2⟩ := h.onto k.1 k.2
      exact ⟨m, (q m).trans (Prod.ext m1 m2)⟩
    · rw [j]; exact var x
    · rw [q]; exact h.con m
    · rw [j] at h2 ⊢
      obtain ⟨t₂, t₁, y, rfl⟩ := hx x
      have h3 := h.agree t₂ t₁ y (congrArg Prod.fst h1) (congrArg Prod.snd h1) (sub_eq_zero.1 h2)
      refine Eq.trans ?_ h3
      have h4 : A₁ (s₂.shift t₂ + s₂.incl y.1, s₁.shift t₁ + s₁.incl y.2) = (d.shift t₁, 0) + (t₂ - t₁) • v + sliceGlue d s A a y := hA t₂ t₁ y
      exact congrArg (fun z : X × G₀ => ((c'.incl (Θ.symm z.1)).2, z.2)) h4
    · let i₁ : (X₂ × X₁) →L[ℝ] ((E₁ × E₂) × K) := ContinuousLinearMap.snd ℝ K ((E₁ × E₂) × K) ∘L (stackDiffE E₁ E₂ K 0 : ((E₂ × K) × (E₁ × K)) →L[ℝ] (K × ((E₁ × E₂) × K))) ∘L ContinuousLinearMap.snd ℝ (V₂ × V₁) ((E₂ × K) × (E₁ × K)) ∘L (c₂.sum c₁).incl
      let Z : (X₂ × X₁) →L[ℝ] (F₂ × F₁) := (P.path t).1 - ((stackValE F₁ F₂).symm : (PUnit.{1} × (F₁ × F₂)) →L[ℝ] (F₂ × F₁)) ∘L ContinuousLinearMap.inr ℝ PUnit.{1} (F₁ × F₂) ∘L (Q.path t).1 ∘L i₁
      refine isCompact_of_slices s₂ s₁ Z ?_
      have k := (hc.path t).add (h.path t)
      refine (congrArg IsCompactOperator (funext fun y => ?_)).mp k
      change ((N.path t).1 (s₂.incl y.1, s₁.incl y.2) - (sF ((M.path t).1 (s.symm (0, y)))).2) + ((sF ((M.path t).1 (s.symm (0, y)))).2 - _) = (P.path t).1 (s₂.incl y.1, s₁.incl y.2) - (stackValE F₁ F₂).symm (PUnit.unit, (Q.path t).1 (stackDiffE E₁ E₂ K 0 ((c₂.sum c₁).incl (s₂.incl y.1, s₁.incl y.2)).2).2)
      rw [sub_add_sub_cancel, hp, j]
  obtain ⟨β, hβ⟩ := key
  refine ⟨_, _, P, β, hβ, hc.congr (fun x => ?_) (fun f => rfl) fun t x => ?_⟩
  · exact Prod.ext (Θ.apply_symm_apply _) rfl
  · exact (conjOp_spec (ContinuousLinearEquiv.refl ℝ (X₂ × X₁)).symm (ContinuousLinearEquiv.refl ℝ (F₂ × F₁)).symm (P.path t) x).trans (hp t x)

/-- **The orientation at a building with two floors**, from the relations between the gluing maps `M` and `Q`: `w = (-1)^{ind L₂ + 1 + m} h ∧ o(L₂) ⊕ o(L₁)`, if `Q` gives the sign `(-1)^m`. -/
theorem IsGluing.orient (h : IsGluing s₂ s₁ d s sF c' M Q Θ a g δ δN lev v) (n : Near s sF T (prodOp (zK ℝ) (prodOp s₂.op s₁.op))) (ε : Or (zK ℝ)) (h₀ : IsIso Φ) (hV : Even (finrank ℝ V₁)) (hN : Even (finrank ℝ N₁))
    {κK : Or (zK K)} {κ₂ : Or (zK V₂)} {κ₁ : Or (zK V₁)} {ν₂ : Or (zK N₂)} {ν₁ : Or (zK N₁)} {q₂ : Or T₂} {q₁ : Or T₁} {r : Or S} {m : ℕ} (hQ : Q.map (stackMatchOr κK q₂ q₁) = sgn m (sumRay r (unitOr h₀)))
    (hΘ : Near Θ (ContinuousLinearEquiv.refl ℝ H) (c'.op B' S) D) {o : Or D} (ho : glue hΘ (constrOr c' B' (conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δ) (sumK (sumK κ₂ κ₁) κK)) (conjOr δN (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δN) (sumK ν₂ ν₁)) r) = o)
    {w : Or T} {op : Or Df} (hw : M.map w = sumRay op (unitOr h₀)) (ha : Near a g Df d.op) (hop : glue ha op = levelOr d ε o) :
    glue n w = sgn (par s₂.op + 1 + m) (sumRay ε (sumRay (levelOr s₂ ε (constrOr c₂ B₂ κ₂ ν₂ q₂)) (levelOr s₁ ε (constrOr c₁ B₁ κ₁ ν₁ q₁)))) := by
  obtain ⟨_, _, P, β, hP, hc⟩ := h.exists_joined n hΘ ha
  exact orient_joined s₂ s₁ d n ε h₀ hV hN hQ hP hΘ ho hw ha hop hc

end Data

end SFT.Orientation
