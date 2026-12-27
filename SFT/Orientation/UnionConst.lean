import SFT.Orientation.UnionDomain

/-!
# Constants at the punctures on a disjoint union

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

The surface of a map is divided into two parts which are open and closed. The operator on the sections with asymptotic constants is the direct sum of the operators of the parts, and the constants are complex, so that their order does not matter.

* `Orientation.glue_colsOr_sum`: columns on a direct sum, `(κ₁ ∧ r₁) ⊕ (κ₂ ∧ r₂) = (κ₁ ⊕ κ₂) ∧ (r₁ ⊕ r₂)` if `κ₂` has even dimension.
* `domS_eq`: the constants of `domS q` are the constants of the parts, and its section is `secS` up to a term which depends on the constants only.
* `floorMapOp_domS`: the operator on the parts, without a compact term. **`floorConstOr_union`**: `floorConstOr` of a disjoint union is the sum of those of the parts.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

/-! ## 1. Columns on a direct sum -/

namespace Orientation

variable {E E₁ E₂ F F₁ F₂ V V₁ V₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [CompleteSpace V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂] [CompleteSpace V₂]

/-- **Columns on a direct sum.** The columns `V₂` of the second summand pass the first operator, which gives no sign if `V₂` has even dimension. The map `S` may add a term to the sections which depends on the columns. -/
theorem glue_colsOr_sum (hV : Even (finrank ℝ V₂)) {T₁ : FredholmOp E₁ F₁} {T₂ : FredholmOp E₂ F₂} {T : FredholmOp E F} (κ₁ : Or (zK V₁)) (κ₂ : Or (zK V₂)) (r₁ : Or T₁) (r₂ : Or T₂) {A : (E₁ × E₂) ≃L[ℝ] E} {Γ : (F₁ × F₂) ≃L[ℝ] F}
    (hn : Near A Γ (prodOp T₁ T₂) T) (δ : (V₁ × V₂) ≃L[ℝ] V) (L : (V₁ × V₂) →L[ℝ] E) (B₁ : V₁ →L[ℝ] F₁) (B₂ : V₂ →L[ℝ] F₂) (B : V →L[ℝ] F) {S : ((V₁ × E₁) × (V₂ × E₂)) ≃L[ℝ] (V × E)}
    (hS : ∀ w, S w = (δ (w.1.1, w.2.1), A (w.1.2, w.2.2) + L (w.1.1, w.2.1))) (h : Near S Γ (prodOp (colsOp B₁ T₁) (colsOp B₂ T₂)) (colsOp B T)) :
    glue h (sumRay (colsOr B₁ κ₁ r₁) (colsOr B₂ κ₂ r₂)) = colsOr B (conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δ) (sumK κ₁ κ₂)) (glue hn (sumRay r₁ r₂)) := by
  have n4 := near_of_eq (four_spec (V₁ := V₁) (V₂ := V₂) T₁ T₂)
  have h4 := conjOr_four κ₁ κ₂ r₁ r₂
  rw [sgn_of_even (hV.mul_right _), ← glue_eq_conjOr n4] at h4
  have c1 := near_cols B₁ T₁
  have c2 := near_cols B₂ T₂
  have c0 := near_cols (0 : (V₁ × V₂) →L[ℝ] (F₁ × F₂)) (prodOp T₁ T₂)
  have ct := near_cols_tri δ hn L (0 : (V₁ × V₂) →L[ℝ] (F₁ × F₂)) B
  rw [← glue_cols_tri δ hn L 0 B, colsOr, colsOr, colsOr, ← glue_sum c1 c2 (c1.sum c2), ← h4, glue_glue n4 _ (n4.trans (c1.sum c2)), glue_glue _ h ((n4.trans (c1.sum c2)).trans h), glue_glue c0 ct (c0.trans ct)]
  exact glue_congr _ _ (fun w => hS _) (fun _ => rfl) _

/-- The same for operators which are equal to those with columns. -/
theorem conjOr_colsOr_sum (hV : Even (finrank ℝ V₂)) {T₁ : FredholmOp E₁ F₁} {T₂ : FredholmOp E₂ F₂} {T : FredholmOp E F} {κ₁ : Or (zK V₁)} {κ₂ : Or (zK V₂)} {κ : Or (zK V)} (r₁ : Or T₁) (r₂ : Or T₂) {A : (E₁ × E₂) ≃L[ℝ] E} {Γ : (F₁ × F₂) ≃L[ℝ] F}
    (hn : Near A Γ (prodOp T₁ T₂) T) (δ : (V₁ × V₂) ≃L[ℝ] V) (hκ : conjOr δ (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv δ) (sumK κ₁ κ₂) = κ) (L : (V₁ × V₂) →L[ℝ] E) {B₁ : V₁ →L[ℝ] F₁} {B₂ : V₂ →L[ℝ] F₂} {B : V →L[ℝ] F}
    {D₁ : FredholmOp (V₁ × E₁) F₁} {D₂ : FredholmOp (V₂ × E₂) F₂} {D : FredholmOp (V × E) F} (e₁ : ∀ v, D₁.1 (ContinuousLinearEquiv.refl ℝ _ v) = ContinuousLinearEquiv.refl ℝ _ ((colsOp B₁ T₁).1 v)) (e₂ : ∀ v, D₂.1 (ContinuousLinearEquiv.refl ℝ _ v) = ContinuousLinearEquiv.refl ℝ _ ((colsOp B₂ T₂).1 v))
    (e₀ : ∀ v, D.1 (ContinuousLinearEquiv.refl ℝ _ v) = ContinuousLinearEquiv.refl ℝ _ ((colsOp B T).1 v)) {S : ((V₁ × E₁) × (V₂ × E₂)) ≃L[ℝ] (V × E)} (hS : ∀ w, S w = (δ (w.1.1, w.2.1), A (w.1.2, w.2.2) + L (w.1.1, w.2.1))) (eS : ∀ w, D.1 (S w) = Γ ((prodOp D₁ D₂).1 w)) :
    conjOr S Γ eS (sumRay (conjOr _ _ e₁ (colsOr B₁ κ₁ r₁)) (conjOr _ _ e₂ (colsOr B₂ κ₂ r₂))) = conjOr _ _ e₀ (colsOr B κ (glue hn (sumRay r₁ r₂))) := by
  have q1 := near_of_eq e₁
  have q2 := near_of_eq e₂
  have q0 := near_of_eq e₀
  have qS := near_of_eq eS
  have qC : Near S Γ (prodOp (colsOp B₁ T₁) (colsOp B₂ T₂)) (colsOp B T) :=
    near_of_eq fun w => (e₀ (S w)).symm.trans ((eS w).trans (congrArg Γ (Prod.ext (e₁ w.1) (e₂ w.2))))
  rw [← hκ, ← glue_colsOr_sum hV κ₁ κ₂ r₁ r₂ hn δ L B₁ B₂ B hS qC, ← glue_eq_conjOr q0, ← glue_eq_conjOr q1, ← glue_eq_conjOr q2, ← glue_eq_conjOr qS, ← glue_sum q1 q2 (q1.sum q2), glue_glue _ _ ((q1.sum q2).trans qS), glue_glue _ _ (qC.trans q0)]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

end Orientation

open NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  (𝒜 : Ambient J Φ) {a : X.S → ℝ} {u : X.S → Q} (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] (ho : HasOrbitEnds W J a u) (D₀ : PunctChoice W J a u) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (m : ℕ)

/-! ## 2. The sections with constants -/

section Domain

variable {I : Type} [Fintype I] (𝒰 : W.Partition I) [∀ i, Fintype (𝒰.sys i).Γ]

/-- **The constants and the section of `domS q`.** -/
theorem domS_eq (q : ∀ i, Dom ((𝒰.sys i).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) hℓ) :
    (domS 𝒰 𝒜 h ho D₀ hℓ m q).1 = 𝒰.constE.symm fun i => (q i).1 := by
  classical
  have hs : ∀ i (y : (𝒰.surf i).S), y ∈ (𝒰.sys i).pts ↔ 𝒰.val i y ∈ W.pts := fun i y => pts_restr (𝒰.sat i)
  have sp := isSplit_map 𝒜 h 𝒰
  let hB' : ∀ i, (mapBundle 𝒜 (𝒰.restr_map h i)).IsMatched := fun i => isMatched_mapBundle 𝒜 (𝒰.restr_map h i)
  let z : W.Γ → ℝ × ℝ := 𝒰.constE.symm fun i => (q i).1
  have hz : ∀ i, 𝒰.constE z i = (q i).1 := fun i => congrFun (𝒰.constE.apply_symm_apply _) i
  choose r hr hr' using fun i => 𝒰.exists_sub_choice 𝒜 h D₀ z i (hℓ.trans (Nat.le_succ ℓ)) m
  choose w hw using fun i => exists_sec (hB' i) (hr i)
  have key : domS 𝒰 𝒜 h ho D₀ hℓ m q = (z, sp.secS (isMatched_mapBundle 𝒜 h) hB' (hℓ.trans (Nat.le_succ ℓ)) m fun i => (q i).2 - w i) := by
    refine sub_eq_zero.1 (fullEv_injective (D₀ := D₀) ho fun y hy => ?_)
    obtain ⟨i, y, rfl⟩ := 𝒰.exists_val y
    have hy' : y ∉ (𝒰.sys i).pts := fun h' => hy ((hs i y).1 h')
    rw [map_sub, domS_apply 𝒰 𝒜 h ho D₀ hℓ m q i hy', sub_eq_zero, fullEv_apply, fullEv_apply, sp.secS_apply, map_sub, hw, hr' i y hy', hz]
    abel
  exact congrArg Prod.fst key

/-- Without constants `domS` is `secS`. -/
theorem domS_inr (x : ∀ i, (sec (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) :
    domS 𝒰 𝒜 h ho D₀ hℓ m (fun i => (0, x i)) = (0, (isSplit_map 𝒜 h 𝒰).secS (isMatched_mapBundle 𝒜 h) (fun i => isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) (hℓ.trans (Nat.le_succ ℓ)) m x) := by
  refine sub_eq_zero.1 (fullEv_injective (D₀ := D₀) ho fun y hy => ?_)
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_val y
  have hy' : y ∉ (𝒰.sys i).pts := fun h' => hy ((pts_restr (𝒰.sat i)).1 h')
  rw [map_sub, domS_apply 𝒰 𝒜 h ho D₀ hℓ m _ i hy', sub_eq_zero, fullEv_apply, fullEv_apply, (isSplit_map 𝒜 h 𝒰).secS_apply, map_zero, map_zero]
  rfl

end Domain

/-! ## 3. The operator and its orientation -/

section Pair

variable (𝒰 : W.Partition Bool) [∀ i, Fintype (𝒰.sys i).Γ]

/-- `domS` for two parts; the part `true` stands first. -/
def pairDom : (Dom ((𝒰.sys true).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h true)) hℓ × Dom ((𝒰.sys false).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h false)) hℓ) ≃L[ℝ] Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ :=
  (boolE fun i => Dom ((𝒰.sys i).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) hℓ).trans (domS 𝒰 𝒜 h ho D₀ hℓ m)

theorem pairDom_true (w) {y : (𝒰.surf true).S} (hy : y ∉ (𝒰.sys true).pts) :
    fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (𝒰.val true y) (pairDom 𝒜 h ho D₀ hℓ m 𝒰 w) = fullEv m (isMatched_mapBundle 𝒜 (𝒰.restr_map h true)) ((𝒰.choice D₀ true).fields 𝒜 (𝒰.restr_map h true)) hℓ y w.1 :=
  domS_apply 𝒰 𝒜 h ho D₀ hℓ m _ true hy

theorem pairDom_false (w) {y : (𝒰.surf false).S} (hy : y ∉ (𝒰.sys false).pts) :
    fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ (𝒰.val false y) (pairDom 𝒜 h ho D₀ hℓ m 𝒰 w) = fullEv m (isMatched_mapBundle 𝒜 (𝒰.restr_map h false)) ((𝒰.choice D₀ false).fields 𝒜 (𝒰.restr_map h false)) hℓ y w.2 :=
  domS_apply 𝒰 𝒜 h ho D₀ hℓ m _ false hy

/-- **The operator of a disjoint union** on the sections with constants is the direct sum. -/
theorem floorMapOp_pairDom (w) : (floorMapOp 𝒜 h ho D₀ hℓ m).1 (pairDom 𝒜 h ho D₀ hℓ m 𝒰 w) =
    (isSplit_map 𝒜 h 𝒰).formU hℓ m ((SFT.Orientation.prodOp (floorMapOp 𝒜 (𝒰.restr_map h true) (𝒰.restr_ends ho true) (𝒰.choice D₀ true) hℓ m) (floorMapOp 𝒜 (𝒰.restr_map h false) (𝒰.restr_ends ho false) (𝒰.choice D₀ false) hℓ m)).1 w) :=
  (mapBundle 𝒜 h).ev_inj fun y => by
  obtain ⟨i, y, rfl⟩ := 𝒰.exists_val y
  have sp := isSplit_map 𝒜 h 𝒰
  have e0 : ∀ q : ∀ i, Dom ((𝒰.sys i).Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) hℓ, (mapBundle 𝒜 h).ev hℓ m (𝒰.val i y) ((floorMapOp 𝒜 h ho D₀ hℓ m).1 (domS 𝒰 𝒜 h ho D₀ hℓ m q)) =
      (mapBundle 𝒜 (𝒰.restr_map h i)).ev hℓ m y ((floorMapOp 𝒜 (𝒰.restr_map h i) (𝒰.restr_ends ho i) (𝒰.choice D₀ i) hℓ m).1 (q i)) := fun q => by
    refine ((D₀.fields 𝒜 h).crFull_ev (isMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) hℓ m _ _ _).trans (Eq.trans ?_ (((𝒰.choice D₀ i).fields 𝒜 (𝒰.restr_map h i)).crFull_ev (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) (isZeroOrder_mapTerm 𝒜 (𝒰.restr_map h i)) hℓ m _ _ y).symm)
    refine (𝒰.cr_restr sp.P sp.K sp.A i y fun hy => ?_).symm.trans ?_
    · exact (mdiff_of_maps (by omega) (sev_mem (isMatched_mapBundle 𝒜 h) _).1 hy).add (((D₀.fields 𝒜 h).smooth _ _ hy).mdifferentiableAt (by simp))
    · exact congrFun (cr_congr_off fun z hz => domS_apply 𝒰 𝒜 h ho D₀ hℓ m q i hz) y
  refine (e0 _).trans (Eq.trans ?_ (sp.formS_apply hℓ _ i y).symm)
  cases i <;> rfl

/-- The constants of the two parts, as constants on the surface. -/
def pairConst : (((𝒰.sys true).Γ → ℝ × ℝ) × ((𝒰.sys false).Γ → ℝ × ℝ)) ≃L[ℝ] (W.Γ → ℝ × ℝ) := (boolE fun i => (𝒰.sys i).Γ → ℝ × ℝ).trans 𝒰.constE.symm.toContinuousLinearEquiv

theorem pairConst_apply (v) (i : Bool) (x : (𝒰.sys i).Γ) : pairConst 𝒰 v ⟨𝒰.val i x.1, x.2⟩ = boolE (fun i => (𝒰.sys i).Γ → ℝ × ℝ) v i x := by
  have e1 : 𝒰.constE (pairConst 𝒰 v) = boolE (fun i => (𝒰.sys i).Γ → ℝ × ℝ) v := 𝒰.constE.apply_symm_apply _
  exact congrFun (congrFun e1 i) x

/-- **`pairDom` is triangular**: it respects the constants, and on the sections it is `secU` up to a term which depends on the constants only. -/
theorem exists_pairDom_eq : ∃ L : (((𝒰.sys true).Γ → ℝ × ℝ) × ((𝒰.sys false).Γ → ℝ × ℝ)) →L[ℝ] (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m,
    ∀ w, pairDom 𝒜 h ho D₀ hℓ m 𝒰 w = (pairConst 𝒰 (w.1.1, w.2.1), (isSplit_map 𝒜 h 𝒰).secU (isMatched_mapBundle 𝒜 h) (fun _ => isMatched_mapBundle 𝒜 _) (hℓ.trans (Nat.le_succ ℓ)) m (w.1.2, w.2.2) + L (w.1.1, w.2.1)) := by
  let S := pairDom 𝒜 h ho D₀ hℓ m 𝒰
  refine ⟨.snd ℝ (W.Γ → ℝ × ℝ) _ ∘L S.toContinuousLinearMap ∘L ((ContinuousLinearMap.inl ℝ ((𝒰.sys true).Γ → ℝ × ℝ) ((sec (isMatched_mapBundle 𝒜 (𝒰.restr_map h true)) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m)).prodMap
      (ContinuousLinearMap.inl ℝ ((𝒰.sys false).Γ → ℝ × ℝ) ((sec (isMatched_mapBundle 𝒜 (𝒰.restr_map h false)) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m))), fun w => ?_⟩
  have hS1 : (S w).1 = pairConst 𝒰 (w.1.1, w.2.1) := (domS_eq 𝒜 h ho D₀ hℓ m 𝒰 _).trans (congrArg 𝒰.constE.symm (funext fun i => by cases i <;> rfl))
  have hS2 : ∀ x y, S ((0, x), (0, y)) = (0, (isSplit_map 𝒜 h 𝒰).secU (isMatched_mapBundle 𝒜 h) (fun _ => isMatched_mapBundle 𝒜 _) (hℓ.trans (Nat.le_succ ℓ)) m (x, y)) := fun x y =>
    (congrArg (domS 𝒰 𝒜 h ho D₀ hℓ m) (funext fun i => by cases i <;> rfl)).trans (domS_inr 𝒜 h ho D₀ hℓ m 𝒰 (boolE (fun i => (sec (isMatched_mapBundle 𝒜 (𝒰.restr_map h i)) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (x, y)))
  refine Prod.ext hS1 ?_
  have e1 : w = ((0, w.1.2), (0, w.2.2)) + ((w.1.1, 0), (w.2.1, 0)) := Prod.ext (Prod.ext (zero_add _).symm (add_zero _).symm) (Prod.ext (zero_add _).symm (add_zero _).symm)
  exact (congrArg (fun w => (S w).2) e1).trans ((congrArg Prod.snd (map_add S _ _)).trans (congrArg (· + _) (congrArg Prod.snd (hS2 _ _))))

/-- **The complex structures `∂_a ↦ R` of the constants** on the two parts give the one on the surface. -/
theorem conjOr_pairConst (h₁ : HasOrbitEnds (𝒰.sys true) J (fun y => a (𝒰.val true y)) (fun y => u (𝒰.val true y))) (h₂ : HasOrbitEnds (𝒰.sys false) J (fun y => a (𝒰.val false y)) (fun y => u (𝒰.val false y))) :
    conjOr (pairConst 𝒰) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv (pairConst 𝒰)) (sumK (vcx (constRot_sq h₁ (𝒰.choice D₀ true))) (vcx (constRot_sq h₂ (𝒰.choice D₀ false)))) = vcx (constRot_sq ho D₀) := by
  rw [sumK_vcx]
  refine conjOr_vcx _ _ _ (fun v => 𝒰.constE.injective (funext fun i => funext fun x => ?_)) _
  rw [EndSystem.Partition.constE_apply, EndSystem.Partition.constE_apply, constRot_apply, pairConst_apply, pairConst_apply]
  cases i <;> rfl

variable {𝒪 : OrbitData W J a u} [DecidableEq W.Γ] [∀ i, DecidableEq (𝒰.sys i).Γ]

set_option maxHeartbeats 1000000 in
/-- **The constants as columns on a disjoint union**: `floorConstOr` of the surface is the sum of those of the two parts. -/
theorem floorConstOr_union (r₁ : Or (floorSec 𝒜 (𝒰.restr_map h true) (𝒰.orbits 𝒪 true).hasOrbitEnds hℓ m)) (r₂ : Or (floorSec 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds hℓ m)) :
    conjOr (pairDom 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒰) ((isSplit_map 𝒜 h 𝒰).formU hℓ m) (floorMapOp_pairDom 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒰)
        (sumRay (floorConstOr 𝒜 (𝒰.restr_map h true) (𝒰.orbits 𝒪 true).hasOrbitEnds (𝒰.choice D₀ true) hℓ m r₁) (floorConstOr 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds (𝒰.choice D₀ false) hℓ m r₂)) =
      floorConstOr 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m (glue (near_union 𝒜 h m 𝒰 𝒪 hℓ) (sumRay r₁ r₂)) := by
  obtain ⟨L, hS⟩ := exists_pairDom_eq 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒰
  have hκ := conjOr_pairConst (J := J) 𝒪.hasOrbitEnds D₀ 𝒰 (𝒰.orbits 𝒪 true).hasOrbitEnds (𝒰.orbits 𝒪 false).hasOrbitEnds
  have hV : Even (finrank ℝ ((𝒰.sys false).Γ → ℝ × ℝ)) := by simp [Module.finrank_pi_fintype]
  have e1 := floorMapOp_eq 𝒜 (𝒰.restr_map h true) (𝒰.orbits 𝒪 true).hasOrbitEnds (𝒰.choice D₀ true) hℓ m
  have e2 := floorMapOp_eq 𝒜 (𝒰.restr_map h false) (𝒰.orbits 𝒪 false).hasOrbitEnds (𝒰.choice D₀ false) hℓ m
  have e0 := floorMapOp_eq 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m
  have eS := floorMapOp_pairDom 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒰
  have key := conjOr_colsOr_sum hV r₁ r₂ (near_union 𝒜 h m 𝒰 𝒪 hℓ) (pairConst 𝒰) hκ L e1 e2 e0 (S := pairDom 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m 𝒰) hS eS
  unfold floorConstOr
  exact key

end Pair

end SFT
