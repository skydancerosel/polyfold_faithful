import SFT.Orientation.PathGlue
import SFT.Orientation.ColumnChange
import SFT.Orientation.ColumnOr

/-!
# The orientation at a building with two floors: the column of the gluing parameter

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.

Let `D₂`, `D₁` be the operators of the upper and of the lower floor, `L₂`, `L₁` their restrictions to the slices of the shifts. The linearization `T` at the building with the two floors is `0 ⊕ L₂ ⊕ L₁` up to a compact operator, the first summand being the parameter `h` of the gluing, which points outward. The operator `D` of
the glued surface has one shift, and `L` is its restriction to the slice. There are two gluing maps along paths: `M : T → L ⊕ Φ` and `N : D₂ ⊕ D₁ → D ⊕ Φ`, `Φ` an isomorphism.

* `IsColumn`: the relation of the two maps. They agree on the slices, the common shift goes to the shift, and the parameter `h` and the shift of the upper floor raise the level of the upper floor, seen from the lower one, by positive amounts.
* **`map_column`**: `N (o₂ ⊕ o₁) = (-1)^{ind L₂ + 1} ε ∧ M (ε ∧ (ε⁻¹o₂ ⊕ ε⁻¹o₁))`. All other entries of the column of `h` are arbitrary.
* **`orient_two_floors`**: if `N (o₂ ⊕ o₁) = (-1)^K o ⊕ 1`, and `M` takes `w` to `ε⁻¹o ⊕ 1`, then `w = (-1)^{ind L₂ + 1 + K} h ∧ ε⁻¹o₂ ⊕ ε⁻¹o₁`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm
open scoped unitInterval

noncomputable section

namespace SFT.Orientation

variable {X₂ X₁ L₂ L₁ F₂ F₁ E F X L H G₀ H₀ : Type*} [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [CompleteSpace X₂] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁] [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [NormedAddCommGroup G₀] [NormedSpace ℝ G₀] [CompleteSpace G₀] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀] [CompleteSpace H₀]

/-! ## 1. Shears of the shifts -/

/-- `(w, y) ↦ (w + α y, y)` does not change the orientations. -/
theorem glue_shearLevel (S : FredholmOp X F) (α : X →L[ℝ] ℝ) (h : Near (shearLevel (ContinuousLinearEquiv.refl ℝ X) α) (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × F)) (prodOp (zK ℝ) S) (prodOp (zK ℝ) S)) (τ : Or (zK ℝ)) (q : Or S) : glue h (sumRay τ q) = sumRay τ q := by
  have e : ∀ y, S.1 (ContinuousLinearEquiv.refl ℝ X y) = ContinuousLinearEquiv.refl ℝ F (S.1 y) := fun _ => rfl
  rw [glue_eq_conjOr h (shearLevel_spec _ α e), conjOr_shearLevel _ α e, conjOr_refl]

/-- The product of the splittings of the shifts, with values in `ℝ × (D ⊕ Φ)`. -/
theorem ShiftSplit.near {D : FredholmOp X F} (d : ShiftSplit D ℝ L) : Near d.toE (punitE F) D (prodOp (zK ℝ) d.op) := near_of_eq d.intertwines

theorem ShiftSplit.glue_near {D : FredholmOp X F} (d : ShiftSplit D ℝ L) (ε : Or (zK ℝ)) (o : Or D) : glue d.near o = sumRay ε (levelOr d ε o) := (glue_eq_conjOr _ d.intertwines o).trans (levelOr_spec d ε o).symm

/-- An operator on a product of two floors is compact if it is compact on the slices. -/
theorem isCompact_of_slices {D₂ : FredholmOp X₂ F₂} {D₁ : FredholmOp X₁ F₁} (s₂ : ShiftSplit D₂ ℝ L₂) (s₁ : ShiftSplit D₁ ℝ L₁) (R : (X₂ × X₁) →L[ℝ] H) (h : IsCompactOperator (R ∘L s₂.incl.prodMap s₁.incl)) : IsCompactOperator R := by
  let p : (X₂ × X₁) →L[ℝ] (L₂ × L₁) := (ContinuousLinearMap.snd ℝ ℝ L₂ ∘L (s₂.toE : X₂ →L[ℝ] (ℝ × L₂))).prodMap (ContinuousLinearMap.snd ℝ ℝ L₁ ∘L (s₁.toE : X₁ →L[ℝ] (ℝ × L₁)))
  let l : (X₂ × X₁) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ L₂ ∘L (s₂.toE : X₂ →L[ℝ] (ℝ × L₂))).prodMap (ContinuousLinearMap.fst ℝ ℝ L₁ ∘L (s₁.toE : X₁ →L[ℝ] (ℝ × L₁)))
  have e : R = (R ∘L s₂.incl.prodMap s₁.incl) ∘L p + (R ∘L s₂.shift.prodMap s₁.shift) ∘L l := ContinuousLinearMap.ext fun x => by
    change R x = R (s₂.incl (s₂.toE x.1).2, s₁.incl (s₁.toE x.2).2) + R (s₂.shift (s₂.toE x.1).1, s₁.shift (s₁.toE x.2).1)
    rw [← map_add, Prod.mk_add_mk, add_comm (s₂.incl _), add_comm (s₁.incl _), s₂.shift_add_incl, s₁.shift_add_incl]
  rw [e]
  exact IsCompactOperator.add (h.comp_clm p) ((isCompactOperator_of_locallyCompactSpace_dom l).clm_comp (R ∘L s₂.shift.prodMap s₁.shift))

/-! ## 2. The relation of the two gluing maps -/

variable {D₂ : FredholmOp X₂ F₂} {D₁ : FredholmOp X₁ F₁} {T : FredholmOp E F} {D : FredholmOp X H} {Φ : FredholmOp G₀ H₀} (s₂ : ShiftSplit D₂ ℝ L₂) (s₁ : ShiftSplit D₁ ℝ L₁) (d : ShiftSplit D ℝ L)
  {s : E ≃L[ℝ] (ℝ × (L₂ × L₁))} {sF : F ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))} {A : E ≃L[ℝ] (L × G₀)} {Γ : F ≃L[ℝ] (H × H₀)} {A' : (X₂ × X₁) ≃L[ℝ] (X × G₀)} {Γ' : (F₂ × F₁) ≃L[ℝ] (H × H₀)}

/-- **The gluing maps `M` for `T` and `N` for the two floors with their shifts belong together.** `s` splits the domain of `T` into the parameter `h` and the two slices, `lev` is the level of the upper floor seen from the lower one. -/
structure IsColumn (s : E ≃L[ℝ] (ℝ × (L₂ × L₁))) (sF : F ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))) (M : PathNear A Γ T (prodOp d.op Φ)) (N : PathNear A' Γ' (prodOp D₂ D₁) (prodOp D Φ)) (lev : X →L[ℝ] ℝ) : Prop where
  /-- The maps of the values agree. -/
  target : ∀ f, Γ' (sF f).2 = Γ f
  /-- The common shift goes to the shift. -/
  shift : ∀ t, A' (s₂.shift t, s₁.shift t) = (d.shift t, 0)
  /-- The maps agree on the slices. -/
  slice : ∀ y : L₂ × L₁, A' (s₂.incl y.1, s₁.incl y.2) = (d.incl (A (s.symm (0, y))).1, (A (s.symm (0, y))).2)
  /-- The slices do not change the level. -/
  lev_slice : ∀ y : L₂ × L₁, lev (d.incl (A (s.symm (0, y))).1) = 0
  lev_shift : lev (d.shift 1) = 0
  /-- The shift of the upper floor raises the level. -/
  lev_upper : 0 < lev (A' (s₂.shift 1, 0)).1
  /-- The parameter raises the level. -/
  lev_param : 0 < lev (d.incl (A (s.symm (1, 0))).1)
  /-- The operators along the two paths agree on the slices up to compact operators. -/
  path : ∀ t, IsCompactOperator fun y : L₂ × L₁ => (N.path t).1 (s₂.incl y.1, s₁.incl y.2) - (sF ((M.path t).1 (s.symm (0, y)))).2

variable {s₂ s₁ d} {M : PathNear A Γ T (prodOp d.op Φ)} {N : PathNear A' Γ' (prodOp D₂ D₁) (prodOp D Φ)} {lev : X →L[ℝ] ℝ}

/-- **The column is triangular with a positive entry**: the shift of the upper floor is `δ h` plus an element of the slices plus a common shift, `δ > 0`. -/
theorem IsColumn.exists_tri (c : IsColumn s₂ s₁ d s sF M N lev) : ∃ (δ β : ℝ) (ℓ : L₂ × L₁), 0 < δ ∧ A' (s₂.shift 1, 0) = (d.shift β + d.incl (A (s.symm (δ, ℓ))).1, (A (s.symm (δ, ℓ))).2) := by
  let c₁ := A' (s₂.shift 1, 0)
  let e := s (A.symm ((d.toE c₁.1).2, c₁.2))
  have he : A (s.symm (e.1, e.2)) = ((d.toE c₁.1).2, c₁.2) := by
    change A (s.symm (s (A.symm _))) = _
    rw [s.symm_apply_apply, A.apply_symm_apply]
  have h1 : c₁ = (d.shift (d.toE c₁.1).1 + d.incl (A (s.symm (e.1, e.2))).1, (A (s.symm (e.1, e.2))).2) := by
    rw [he]; exact Prod.ext (d.shift_add_incl c₁.1).symm rfl
  have h2 : A (s.symm (e.1, e.2)) = e.1 • A (s.symm (1, 0)) + A (s.symm (0, e.2)) := by
    rw [← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 2
    exact Prod.ext (by simp) (by simp)
  have h3 : lev c₁.1 = e.1 * lev (d.incl (A (s.symm (1, 0))).1) := by
    have a1 : lev c₁.1 = lev (d.shift (d.toE c₁.1).1 + d.incl (A (s.symm (e.1, e.2))).1) := congrArg lev (congrArg Prod.fst h1)
    have a2 : d.shift (d.toE c₁.1).1 = (d.toE c₁.1).1 • d.shift 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [a1, map_add, a2, map_smul, c.lev_shift, smul_zero, zero_add, h2]
    change lev (d.incl (e.1 • (A (s.symm (1, 0))).1 + (A (s.symm (0, e.2))).1)) = _
    rw [map_add, map_add, c.lev_slice, add_zero, map_smul, map_smul, smul_eq_mul]
  refine ⟨e.1, (d.toE c₁.1).1, e.2, ?_, h1⟩
  have h4 := c.lev_upper
  change 0 < lev c₁.1 at h4
  rw [h3] at h4
  exact (pos_iff_pos_of_mul_pos h4).2 c.lev_param

/-- The multiplication by a positive number keeps the orientations of `ℝ`. -/
theorem conjOr_posScale {δ : ℝ} (hδ : 0 < δ) (ε : Or (zK ℝ)) : conjOr (ContinuousLinearEquiv.smulLeft (Units.mk0 δ hδ.ne')) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) ε = ε := by
  have h := conjOr_of_path (K := ℝ) (fun t : I => ContinuousLinearEquiv.smulLeft (Units.mk0 (1 + (t : ℝ) * (δ - 1)) (seg_pos hδ t).ne'))
    (continuous_clm_of_apply fun x => (continuous_const.add (continuous_subtype_val.mul continuous_const)).mul continuous_const) (fun x => by change (1 + (0 : ℝ) * (δ - 1)) * x = x; ring) ε
  have e : ContinuousLinearEquiv.smulLeft (Units.mk0 (1 + ((1 : I) : ℝ) * (δ - 1)) (seg_pos hδ 1).ne') = (ContinuousLinearEquiv.smulLeft (Units.mk0 δ hδ.ne') : ℝ ≃L[ℝ] ℝ) := by
    refine congrArg _ (Units.ext ?_)
    change 1 + (1 : ℝ) * (δ - 1) = δ; ring
  rwa [e] at h

/-! ## 3. The two gluing maps on orientations -/

/-- The map `D₂ ⊕ D₁ → 0 ⊕ T` and its value on the orientations, for a triangular column. -/
theorem exists_near_column (n : Near s sF T (prodOp (zK ℝ) (prodOp s₂.op s₁.op))) {δ : ℝ} (hδ : 0 < δ) (β : ℝ) (ℓ : L₂ × L₁) (ε : Or (zK ℝ)) (o₂ : Or D₂) (o₁ : Or D₁) :
    ∃ (B : (X₂ × X₁) ≃L[ℝ] (ℝ × E)) (B' : (F₂ × F₁) ≃L[ℝ] (PUnit.{1} × F)) (k : Near B B' (prodOp D₂ D₁) (prodOp (zK ℝ) T)),
      (∀ a b y, B (s₂.shift a + s₂.incl y.1, s₁.shift b + s₁.incl y.2) = (b + β * (a - b), s.symm (δ * (a - b), y + (a - b) • ℓ))) ∧ (∀ f, B' f = (PUnit.unit, sF.symm (PUnit.unit, f))) ∧
        glue k (sumRay o₂ o₁) = sgn (par s₂.op + 1) (sumRay ε (glue n.symm (sumRay ε (sumRay (levelOr s₂ ε o₂) (levelOr s₁ ε o₁))))) := by
  have k1 := s₂.near.sum s₁.near
  have k2 := near_of_eq (stack_intertwines (K := ℝ) s₂.op s₁.op)
  let α : (ℝ × (L₂ × L₁)) →L[ℝ] ℝ := β • ContinuousLinearMap.fst ℝ ℝ (L₂ × L₁)
  have k3 : Near (shearLevel (ContinuousLinearEquiv.refl ℝ (ℝ × (L₂ × L₁))) α) (ContinuousLinearEquiv.refl ℝ (PUnit.{1} × (PUnit.{1} × (F₂ × F₁)))) (prodOp (zK ℝ) (prodOp (zK ℝ) (prodOp s₂.op s₁.op))) (prodOp (zK ℝ) (prodOp (zK ℝ) (prodOp s₂.op s₁.op))) :=
    near_of_eq (shearLevel_spec _ α fun _ => rfl)
  let δe : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.smulLeft (Units.mk0 δ hδ.ne')
  have j4 := near_triE δe (near_id (prodOp s₂.op s₁.op)) (ContinuousLinearMap.toSpanSingleton ℝ ℓ)
  have k4 := (near_id (zK ℝ)).sum j4
  have k5 := (near_id (zK ℝ)).sum n.symm
  refine ⟨_, _, (((k1.trans k2).trans k3).trans k4).trans k5, fun a b y => ?_, fun f => rfl, ?_⟩
  · have e2 : s₂.toE (s₂.shift a + s₂.incl y.1) = (a, y.1) := by rw [map_add, s₂.toE_shift, s₂.toE_incl]; simp
    have e1 : s₁.toE (s₁.shift b + s₁.incl y.2) = (b, y.2) := by rw [map_add, s₁.toE_shift, s₁.toE_incl]; simp
    have e3 : stackE L₂ L₁ ℝ (s₂.toE (s₂.shift a + s₂.incl y.1), s₁.toE (s₁.shift b + s₁.incl y.2)) = (b, (a - b, y)) := by rw [stackE_apply, e2, e1]
    change ((stackE L₂ L₁ ℝ _).1 + β * (stackE L₂ L₁ ℝ _).2.1, s.symm (δ * (stackE L₂ L₁ ℝ _).2.1, (stackE L₂ L₁ ℝ _).2.2 + (stackE L₂ L₁ ℝ _).2.1 • ℓ)) = _
    erw [e3]
  · rw [← glue_glue (((k1.trans k2).trans k3).trans k4) k5, ← glue_glue ((k1.trans k2).trans k3) k4, ← glue_glue (k1.trans k2) k3, ← glue_glue k1 k2, glue_sum s₂.near s₁.near, s₂.glue_near ε, s₁.glue_near ε, glue_eq_conjOr k2 (stack_intertwines s₂.op s₁.op), conjOr_stack_real,
      glue_sgn, glue_sgn, glue_sgn, glue_shearLevel, glue_sum (near_id (zK ℝ)) j4, glue_triangular, conjOr_posScale hδ, glue_refl, glue_refl, glue_sum (near_id (zK ℝ)) n.symm, glue_refl]
    exact near_id _

/-- The map `D ⊕ Φ → 0 ⊕ (L ⊕ Φ)`. -/
theorem near_front (d : ShiftSplit D ℝ L) (Φ : FredholmOp G₀ H₀) : Near ((d.toE.prodCongr (ContinuousLinearEquiv.refl ℝ G₀)).trans (ContinuousLinearEquiv.prodAssoc ℝ ℝ L G₀)) (((punitE H).prodCongr (ContinuousLinearEquiv.refl ℝ H₀)).trans (ContinuousLinearEquiv.prodAssoc ℝ PUnit.{1} H H₀))
    (prodOp D Φ) (prodOp (zK ℝ) (prodOp d.op Φ)) := (d.near.sum (near_id Φ)).trans (near_assoc _ _ _)

theorem glue_front (d : ShiftSplit D ℝ L) (Φ : FredholmOp G₀ H₀) (ε : Or (zK ℝ)) (o : Or D) (p : Or Φ) : glue (near_front d Φ) (sumRay o p) = sumRay ε (sumRay (levelOr d ε o) p) := by
  rw [← glue_glue (d.near.sum (near_id Φ)) (near_assoc _ _ _) (near_front d Φ), glue_sum d.near (near_id Φ), d.glue_near ε, glue_refl, glue_assoc]

/-- **The sign of the shifts at two floors, for the glued operators.** `N` takes `o₂ ⊕ o₁` to `(-1)^{ind L₂ + 1}` times the shift, followed by the image under `M` of `h ∧ (ε⁻¹ o₂ ⊕ ε⁻¹ o₁)`. The parities of the two floors are arbitrary. -/
theorem IsColumn.map_column (c : IsColumn s₂ s₁ d s sF M N lev) (n : Near s sF T (prodOp (zK ℝ) (prodOp s₂.op s₁.op))) (ε : Or (zK ℝ)) (o₂ : Or D₂) (o₁ : Or D₁) :
    glue (near_front d Φ) (N.map (sumRay o₂ o₁)) = sgn (par s₂.op + 1) (sumRay ε (M.map (glue n.symm (sumRay ε (sumRay (levelOr s₂ ε o₂) (levelOr s₁ ε o₁)))))) := by
  obtain ⟨δ, β, ℓ, hδ, hc⟩ := c.exists_tri
  obtain ⟨B, B', k, hB, hB', hk⟩ := exists_near_column (s₂ := s₂) (s₁ := s₁) n hδ β ℓ ε o₂ o₁
  rw [← N.map_after (near_front d Φ), ← M.map_addLeft, ← PathNear.map_sgn, ← hk, ← (M.addLeft (zK ℝ)).map_before k]
  refine PathNear.map_congr _ _ (fun v => ?_) (fun f => ?_) (fun t => ?_) _
  · -- the two maps of the domains
    obtain ⟨a, b, y, rfl⟩ : ∃ (a b : ℝ) (y : L₂ × L₁), v = (s₂.shift a + s₂.incl y.1, s₁.shift b + s₁.incl y.2) :=
      ⟨(s₂.toE v.1).1, (s₁.toE v.2).1, ((s₂.toE v.1).2, (s₁.toE v.2).2), Prod.ext (s₂.shift_add_incl v.1).symm (s₁.shift_add_incl v.2).symm⟩
    let g := A (s.symm (δ * (a - b), y + (a - b) • ℓ))
    have hg : g = (a - b) • A (s.symm (δ, ℓ)) + A (s.symm (0, y)) := by
      rw [← map_smul, ← map_smul, ← map_add, ← map_add]
      refine congrArg (fun w => A (s.symm w)) (Prod.ext ?_ ?_)
      · change δ * (a - b) = (a - b) * δ + 0; ring
      · exact add_comm _ _
    have hv : ((s₂.shift a + s₂.incl y.1, s₁.shift b + s₁.incl y.2) : X₂ × X₁) = (s₂.shift b, s₁.shift b) + (a - b) • (s₂.shift 1, (0 : X₁)) + (s₂.incl y.1, s₁.incl y.2) := by
      refine Prod.ext ?_ ?_
      · change s₂.shift a + s₂.incl y.1 = s₂.shift b + (a - b) • s₂.shift 1 + s₂.incl y.1
        rw [← map_smul, ← map_add, smul_eq_mul, mul_one, add_sub_cancel]
      · change s₁.shift b + s₁.incl y.2 = s₁.shift b + (a - b) • (0 : X₁) + s₁.incl y.2
        rw [smul_zero, add_zero]
    have hx : A' (s₂.shift a + s₂.incl y.1, s₁.shift b + s₁.incl y.2) = (d.shift (b + β * (a - b)) + d.incl g.1, g.2) := by
      rw [hv, map_add, map_add, map_smul, c.shift, hc, c.slice, hg]
      refine Prod.ext ?_ ?_
      · change d.shift b + (a - b) • (d.shift β + d.incl (A (s.symm (δ, ℓ))).1) + d.incl (A (s.symm (0, y))).1 = d.shift (b + β * (a - b)) + d.incl ((a - b) • (A (s.symm (δ, ℓ))).1 + (A (s.symm (0, y))).1)
        have e : β * (a - b) = (a - b) • β := mul_comm _ _
        rw [map_add, map_add, map_smul, smul_add, e, map_smul]; abel
      · change 0 + (a - b) • (A (s.symm (δ, ℓ))).2 + (A (s.symm (0, y))).2 = (a - b) • (A (s.symm (δ, ℓ))).2 + (A (s.symm (0, y))).2
        rw [zero_add]
    have e1 : d.toE (d.shift (b + β * (a - b)) + d.incl g.1) = (b + β * (a - b), g.1) := by rw [map_add, d.toE_shift, d.toE_incl]; simp
    have l1 : ((A'.trans ((d.toE.prodCongr (ContinuousLinearEquiv.refl ℝ G₀)).trans (ContinuousLinearEquiv.prodAssoc ℝ ℝ L G₀))) (s₂.shift a + s₂.incl y.1, s₁.shift b + s₁.incl y.2)) = (b + β * (a - b), g) := by
      change ContinuousLinearEquiv.prodAssoc ℝ ℝ L G₀ (d.toE.prodCongr (ContinuousLinearEquiv.refl ℝ G₀) (A' _)) = _
      rw [hx]
      have e2 := congrArg Prod.fst e1
      have e3 := congrArg Prod.snd e1
      exact Prod.ext e2 (Prod.ext e3 rfl)
    have l2 : (B.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr A)) (s₂.shift a + s₂.incl y.1, s₁.shift b + s₁.incl y.2) = (b + β * (a - b), g) := by
      change (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr A (B _) = _
      rw [hB]; rfl
    exact l1.trans l2.symm
  · -- the two maps of the values
    have e : Γ' f = Γ (sF.symm (PUnit.unit, f)) := by rw [← c.target, sF.apply_symm_apply]
    change ((PUnit.unit, Γ' f) : PUnit.{1} × (H × H₀)) = (ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr Γ (B' f)
    rw [hB', e]; rfl
  · -- the two paths
    refine isCompact_of_slices s₂ s₁ _ ?_
    have h0 : ∀ y : L₂ × L₁, B (s₂.incl y.1, s₁.incl y.2) = (0, s.symm (0, y)) := fun y => by
      have := hB 0 0 y
      simpa using this
    have h1 : ∀ f, B'.symm (PUnit.unit, f) = (sF f).2 := fun f => by
      rw [B'.symm_apply_eq, hB']
      exact Prod.ext rfl (by change f = sF.symm (sF f); rw [sF.symm_apply_apply])
    have h2 := (c.path t).neg
    refine (congrArg IsCompactOperator (funext fun y => ?_)).mp h2
    change -((N.path t).1 (s₂.incl y.1, s₁.incl y.2) - (sF ((M.path t).1 (s.symm (0, y)))).2) = B'.symm ((prodOp (zK ℝ) (M.path t)).1 (B.symm.symm (s₂.incl y.1, s₁.incl y.2))) - (N.path t).1 (s₂.incl y.1, s₁.incl y.2)
    have h3 : (prodOp (zK ℝ) (M.path t)).1 (B.symm.symm (s₂.incl y.1, s₁.incl y.2)) = (PUnit.unit, (M.path t).1 (s.symm (0, y))) := by
      change (prodOp (zK ℝ) (M.path t)).1 (B (s₂.incl y.1, s₁.incl y.2)) = _
      rw [h0]; rfl
    rw [h3, h1, neg_sub]

/-- **The orientation at a building with two floors.** Let `N` take `o₂ ⊕ o₁` to `(-1)^K o ⊕ p`, and let `M` take the orientation `w` of `T` to `ε⁻¹ o ⊕ p`. Then `w = (-1)^{ind L₂ + 1 + K} h ∧ (ε⁻¹ o₂ ⊕ ε⁻¹ o₁)`: this is the rule for the orientation of the boundary, with `h` the outward parameter first and the upper
floor before the lower one. -/
theorem IsColumn.orient_two_floors (c : IsColumn s₂ s₁ d s sF M N lev) (n : Near s sF T (prodOp (zK ℝ) (prodOp s₂.op s₁.op))) (ε : Or (zK ℝ)) {o₂ : Or D₂} {o₁ : Or D₁} {o : Or D} {p : Or Φ} {w : Or T} {K : ℕ} (hN : N.map (sumRay o₂ o₁) = sgn K (sumRay o p))
    (hM : M.map w = sumRay (levelOr d ε o) p) : glue n w = sgn (par s₂.op + 1 + K) (sumRay ε (sumRay (levelOr s₂ ε o₂) (levelOr s₁ ε o₁))) := by
  have h := c.map_column n ε o₂ o₁
  rw [hN, glue_sgn, glue_front d Φ ε, ← hM, ← sumRay_sgn_right, ← sumRay_sgn_right, ← M.map_sgn, ← M.map_sgn] at h
  have h1 := M.map_injective (sumRay_right_cancel h)
  have h2 := congrArg (glue n) h1
  rw [glue_sgn, glue_sgn] at h2
  have h3 : glue n (glue n.symm (sumRay ε (sumRay (levelOr s₂ ε o₂) (levelOr s₁ ε o₁)))) = sumRay ε (sumRay (levelOr s₂ ε o₂) (levelOr s₁ ε o₁)) := glue_symm_glue n.symm _
  rw [h3] at h2
  have h4 := congrArg (sgn K) h2
  rw [sgn_sgn, sgn_of_even (Even.add_self K), sgn_sgn, add_comm K] at h4
  exact h4

end SFT.Orientation
