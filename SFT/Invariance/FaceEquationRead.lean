import SFT.Invariance.FaceEquation
import SFT.Orientation.NeckMatchStab
import SFT.Orientation.RetractStab

/-!
# The equation at a face, read by stabilizations

Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (Springer 2021), §6.4–6.6; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8.

At a face the operator `T` is, in the coordinates `a₂`, `g₂`, a column next to `T_u ⊕ T_v ⊕ T_C`, `T_C` an isomorphism. Let `(c_u, π_u)`, `(c_v, π_v)` stabilize `T_u` and `T_v`. Then `T` is stabilized by the columns `(c_u, c_v)` and the conditions `(π_u, π_v, ρ)`, `ρ` the first coordinate of `a₂`. The equation
`w = (-1)^j h ∧ (o_u ⊕ o_v ⊕ (1 ⊗ 1*))` is the same as an equation between the readings of `w`, `o_u` and `o_v`. The sign in it depends only on `j`, on the parities of the indices of `T_u`, `T_v`, and on the dimensions of the columns and conditions. So the equation holds for one operator if and only if it holds for another one with the
same readings.

* `Stab.prodS`, `Stab.good_prodS`, **`Stab.read_prodS`**: the stabilization of `T_u ⊕ T_v` and its reading;
* `faceStab`, `good_faceStab`: the stabilization of `T`;
* **`isFaceEquation_iff_read`**: the equation in terms of the readings;
* **`IsFaceEquation.transfer`**: from one operator to another one with the same readings; `IsFaceEquation.transfer_total`: the same for every stabilization with these columns and conditions.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm

noncomputable section

namespace SFT.Orientation

/-! ## 1. The sum of two stabilizations -/

section Prod

variable {E F C K E' F' C' K' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
  [NormedAddCommGroup C] [NormedSpace ℝ C] [FiniteDimensional ℝ C] [CompleteSpace C] [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] [NormedAddCommGroup C'] [NormedSpace ℝ C'] [FiniteDimensional ℝ C'] [CompleteSpace C'] [NormedAddCommGroup K'] [NormedSpace ℝ K'] [FiniteDimensional ℝ K'] [CompleteSpace K']

/-- The columns `c`, `c'` and the conditions `π`, `π'`, side by side. -/
def Stab.prodS (𝒮 : Stab E F C K) (𝒮' : Stab E' F' C' K') : Stab (E × E') (F × F') (C × C') (K × K') := ⟨𝒮.c.prodMap 𝒮'.c, 𝒮.π.prodMap 𝒮'.π⟩

/-- **The orientation `q ⊕ q'`** of `0 : C × C' → K × K'`. -/
def zeroCKSum (q : Or (zeroCK C K)) (q' : Or (zeroCK C' K')) : Or (zeroCK (C × C') (K × K')) :=
  conjOr (ContinuousLinearEquiv.refl ℝ (C × C')) (ContinuousLinearEquiv.refl ℝ (K × K')) (T := prodOp (zeroCK C K) (zeroCK C' K')) (fun _ => rfl) (sumRay q q')

variable {𝒮 : Stab E F C K} {𝒮' : Stab E' F' C' K'} {T : FredholmOp E F} {T' : FredholmOp E' F'}

theorem Stab.op_prodS (v : (E × E') × (C × C')) : (prodOp (𝒮.op T) (𝒮'.op T')).1 (ContinuousLinearEquiv.prodProdProdComm ℝ E E' C C' v) = ContinuousLinearEquiv.prodProdProdComm ℝ F F' K K' (((𝒮.prodS 𝒮').op (prodOp T T')).1 v) := rfl

theorem Stab.good_prodS (h : 𝒮.Good T) (h' : 𝒮'.Good T') : (𝒮.prodS 𝒮').Good (prodOp T T') := by
  refine IsIso.conj (A := (ContinuousLinearEquiv.prodProdProdComm ℝ E E' C C').symm) (Γ := (ContinuousLinearEquiv.prodProdProdComm ℝ F F' K K').symm) (h.sum h') fun v => ?_
  rw [ContinuousLinearEquiv.eq_symm_apply, ← Stab.op_prodS, ContinuousLinearEquiv.apply_symm_apply]

/-- **The reading of `r ⊕ r'`** is `(-1)^{ind T' (dim C + dim K)} q ⊕ q'`, `q` and `q'` the readings of `r` and `r'`. -/
theorem Stab.read_prodS (h : 𝒮.Good T) (h' : 𝒮'.Good T') (h'' : (𝒮.prodS 𝒮').Good (prodOp T T')) (r : Or T) (r' : Or T') : Stab.read h'' (sumRay r r') = sgn (par T' * par (zeroCK C K)) (zeroCKSum (Stab.read h r) (Stab.read h' r')) := by
  refine Stab.read_eq_of h'' (conjOr_injective _ _ Stab.op_prodS ?_)
  have e0 : ∀ v, (prodOp (prodOp T (zeroCK C K)) (prodOp T' (zeroCK C' K'))).1 (ContinuousLinearEquiv.prodProdProdComm ℝ E E' C C' v) = ContinuousLinearEquiv.prodProdProdComm ℝ F F' K K' ((prodOp (prodOp T T') (zeroCK (C × C') (K × K'))).1 v) := fun _ => rfl
  have e1 : ∀ v, (prodOp (prodOp T (zeroCK C K)) (prodOp T' (zeroCK C' K'))).1 (ContinuousLinearEquiv.prodProdProdComm ℝ E E' C C' v) = ContinuousLinearEquiv.prodProdProdComm ℝ F F' K K' ((prodOp (prodOp T T') (prodOp (zeroCK C K) (zeroCK C' K'))).1 v) := fun _ => rfl
  -- the sum with `q ⊕ q'`, before the exchange
  have h1 : conjOr _ _ e0 (sumRay (sumRay r r') (zeroCKSum (Stab.read h r) (Stab.read h' r'))) = sgn (par T' * par (zeroCK C K)) (sumRay (sumRay r (Stab.read h r)) (sumRay r' (Stab.read h' r'))) := by
    have i : ∀ v, (prodOp T T').1 (ContinuousLinearEquiv.refl ℝ (E × E') v) = ContinuousLinearEquiv.refl ℝ (F × F') ((prodOp T T').1 v) := fun _ => rfl
    have h2 := conj_sumRay _ _ i (ContinuousLinearEquiv.refl ℝ (C × C')) (ContinuousLinearEquiv.refl ℝ (K × K')) (S := prodOp (zeroCK C K) (zeroCK C' K')) (S' := zeroCK (C × C') (K × K')) (fun _ => rfl) (fun _ => rfl) (sumRay r r') (sumRay (Stab.read h r) (Stab.read h' r'))
    rw [conjOr_refl i] at h2
    refine (congrArg (conjOr _ _ e0) h2.symm).trans ?_
    exact (conjOr_conjOr_congr _ e0 e1 (fun _ => rfl) (fun _ => rfl) _).trans (conjOr_middle e1 _ _ _ _)
  rw [← tr_conj _ _ e0 Stab.op_prodS ((𝒮.prodS 𝒮').cpt_op (prodOp T T')) ((𝒮.cpt_op T).sum (𝒮'.cpt_op T')), sumRay_sgn_right, conjOr_sgn, h1, sgn_sgn, sgn_of_even (Even.add_self _), tr_sum (𝒮.cpt_op T) (𝒮'.cpt_op T'), Stab.read_spec, Stab.read_spec, sumRay_unitOr h h']
  exact (conjOr_unitOr h'' (h.sum h') Stab.op_prodS).symm

theorem zeroCKSum_injective {q q₁ : Or (zeroCK C K)} {q' : Or (zeroCK C' K')} (h : zeroCKSum q q' = zeroCKSum q₁ q') : q = q₁ := sumRay_left_cancel (conjOr_injective _ _ _ h)

end Prod

section Swap

variable {E N G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N] [NormedSpace ℝ N] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- `a` with the first coordinate in the last place. -/
def backE (a : E ≃L[ℝ] (N × G)) : E ≃L[ℝ] (G × N) := a.trans (ContinuousLinearEquiv.prodComm ℝ N G)

theorem backE_symm_apply (a : E ≃L[ℝ] (N × G)) (x : G) (s : N) : (backE a).symm (x, s) = a.symm (s, x) := rfl

end Swap

/-! ## 2. The stabilization at a face -/

variable {E F E₀ F₀ E₀' F₀' C₁ D₁ Cu Ku Cv Kv : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀]
  [NormedAddCommGroup E₀'] [NormedSpace ℝ E₀'] [CompleteSpace E₀'] [NormedAddCommGroup F₀'] [NormedSpace ℝ F₀'] [CompleteSpace F₀'] [NormedAddCommGroup C₁] [NormedSpace ℝ C₁] [CompleteSpace C₁] [NormedAddCommGroup D₁] [NormedSpace ℝ D₁] [CompleteSpace D₁]
  [NormedAddCommGroup Cu] [NormedSpace ℝ Cu] [FiniteDimensional ℝ Cu] [CompleteSpace Cu] [NormedAddCommGroup Ku] [NormedSpace ℝ Ku] [FiniteDimensional ℝ Ku] [CompleteSpace Ku] [NormedAddCommGroup Cv] [NormedSpace ℝ Cv] [FiniteDimensional ℝ Cv] [CompleteSpace Cv] [NormedAddCommGroup Kv] [NormedSpace ℝ Kv] [FiniteDimensional ℝ Kv] [CompleteSpace Kv]
  (a₂ : E ≃L[ℝ] (ℝ × ((E₀ × E₀') × C₁))) (g₂ : F ≃L[ℝ] ((F₀ × F₀') × D₁)) {T : FredholmOp E F} {Tu : FredholmOp E₀ F₀} {Tv : FredholmOp E₀' F₀'} {Tc : FredholmOp C₁ D₁} (𝒮u : Stab E₀ F₀ Cu Ku) (𝒮v : Stab E₀' F₀' Cv Kv)

/-- The stabilization of the restriction to `ρ = 0`: the columns are `0` over the cylinders, and the conditions do not see `C₁`. -/
def floorStab : Stab ((E₀ × E₀') × C₁) F (Cu × Cv) (Ku × Kv) := ⟨(g₂.symm : ((F₀ × F₀') × D₁) →L[ℝ] F) ∘L (ContinuousLinearMap.inl ℝ (F₀ × F₀') D₁) ∘L (𝒮u.prodS 𝒮v).c, (𝒮u.prodS 𝒮v).π ∘L ContinuousLinearMap.fst ℝ (E₀ × E₀') C₁⟩

/-- **The stabilization of `T`**: the columns `(c_u, c_v)`, `0` over the cylinders, and the conditions `(π_u, π_v, ρ)`. -/
def faceStab : Stab E F (Cu × Cv) ((Ku × Kv) × ℝ) := Stab.extK (N := ℝ) (backE a₂) (floorStab (C₁ := C₁) g₂ 𝒮u 𝒮v)

theorem faceStab_c (x : Cu × Cv) : (faceStab a₂ g₂ 𝒮u 𝒮v).c x = g₂.symm ((𝒮u.c x.1, 𝒮v.c x.2), 0) := rfl

theorem faceStab_π (v : E) : (faceStab a₂ g₂ 𝒮u 𝒮v).π v = ((𝒮u.π (a₂ v).2.1.1, 𝒮v.π (a₂ v).2.1.2), (a₂ v).1) := rfl

variable {a₂ g₂ 𝒮u 𝒮v}

theorem floorStab_compat : Stab.Compat (ContinuousLinearEquiv.refl ℝ ((E₀ × E₀') × C₁)) g₂ (floorStab (C₁ := C₁) g₂ 𝒮u 𝒮v) (𝒮u.prodS 𝒮v) where
  c_eq _ := g₂.apply_symm_apply _
  π_eq _ := rfl

/-- The restriction of `T` to `ρ = 0`. -/
theorem conjOp_floor (D : FredholmOp ((E₀ × E₀') × C₁) ((F₀ × F₀') × D₁)) (v) : D.1 (ContinuousLinearEquiv.refl ℝ ((E₀ × E₀') × C₁) v) = g₂ ((conjOp (ContinuousLinearEquiv.refl ℝ ((E₀ × E₀') × C₁)) g₂.symm D).1 v) := (g₂.apply_symm_apply _).symm

theorem good_floorStab (ic : IsIso Tc) (h : (𝒮u.prodS 𝒮v).Good (prodOp Tu Tv)) : (floorStab (C₁ := C₁) g₂ 𝒮u 𝒮v).Good (conjOp (ContinuousLinearEquiv.refl ℝ ((E₀ × E₀') × C₁)) g₂.symm (prodOp (prodOp Tu Tv) Tc)) :=
  (Stab.good_split floorStab_compat (conjOp_floor _) ic).2 h

theorem restr_floor (he : ∀ x, g₂ (T.1 (a₂.symm (0, x))) = (prodOp (prodOp Tu Tv) Tc).1 x) (x) : T.1 ((backE a₂).symm (x, 0)) = (conjOp (ContinuousLinearEquiv.refl ℝ ((E₀ × E₀') × C₁)) g₂.symm (prodOp (prodOp Tu Tv) Tc)).1 x :=
  (g₂.symm_apply_apply _).symm.trans (congrArg g₂.symm (he x))

/-- `T` is stabilized if `T_u` and `T_v` are. -/
theorem good_faceStab (he : ∀ x, g₂ (T.1 (a₂.symm (0, x))) = (prodOp (prodOp Tu Tv) Tc).1 x) (ic : IsIso Tc) (hu : 𝒮u.Good Tu) (hv : 𝒮v.Good Tv) : (faceStab a₂ g₂ 𝒮u 𝒮v).Good T :=
  (Stab.good_extK (N := ℝ) (e := backE a₂) (restr_floor he)).2 (good_floorStab ic (Stab.good_prodS hu hv))

/-! ## 3. The equation and the readings -/

/-- **`h ∧ r` and `r ⊕ h`.** -/
theorem glue_cutOr {D : FredholmOp ((E₀ × E₀') × C₁) ((F₀ × F₀') × D₁)} {B : ℝ →L[ℝ] (F₀ × F₀') × D₁} (nr : Near a₂ g₂ T (colsOp B D)) (hT : ∀ x, T.1 ((backE a₂).symm (x, 0)) = (conjOp (ContinuousLinearEquiv.refl ℝ ((E₀ × E₀') × C₁)) g₂.symm D).1 x) (r : Or D) :
    glue nr (cutOr (N := ℝ) (e := backE a₂) hT lineK (conjOr _ _ (conjOp_spec (ContinuousLinearEquiv.refl ℝ ((E₀ × E₀') × C₁)) g₂.symm D) r)) = sgn (par D) (colsOr B lineK r) := by
  have e1 : ∀ v, (prodOp D (zK ℝ)).1 (ContinuousLinearEquiv.prodComm ℝ ℝ ((E₀ × E₀') × C₁) v) = ContinuousLinearEquiv.prodComm ℝ PUnit.{1} ((F₀ × F₀') × D₁) ((prodOp (zK ℝ) D).1 v) := fun _ => rfl
  have e2 := conjOp_spec (ContinuousLinearEquiv.refl ℝ ((E₀ × E₀') × C₁)) g₂.symm D
  have e3 : ∀ v, (zK ℝ).1 (ContinuousLinearEquiv.refl ℝ ℝ v) = ContinuousLinearEquiv.refl ℝ PUnit.{1} ((zK ℝ).1 v) := fun _ => rfl
  have e4 : ∀ v, (prodOp (conjOp (ContinuousLinearEquiv.refl ℝ ((E₀ × E₀') × C₁)) g₂.symm D) (zK ℝ)).1 ((ContinuousLinearEquiv.refl ℝ ((E₀ × E₀') × C₁)).prodCongr (ContinuousLinearEquiv.refl ℝ ℝ) v) = g₂.symm.prodCongr (ContinuousLinearEquiv.refl ℝ PUnit.{1}) ((prodOp D (zK ℝ)).1 v) := fun v => Prod.ext (e2 v.1) rfl
  have s1 := sumRay_swap e1 lineK r
  have s2 := conj_sumRay _ _ e2 _ _ e3 e4 r lineK
  rw [conjOr_refl e3] at s2
  have s3 := congrArg (conjOr _ _ e4) s1
  rw [conjOr_sgn, s2, par_zK, finrank_self, one_mul, ← glue_eq_conjOr (near_of_eq e1) e1, ← glue_eq_conjOr (near_of_eq e4) e4, glue_glue (near_of_eq e1) (near_of_eq e4) ((near_of_eq e1).trans (near_of_eq e4))] at s3
  have s4 : glue nr (cutOr (N := ℝ) (e := backE a₂) hT lineK (conjOr _ _ e2 r)) = sgn (par D) (glue nr (glue (near_ker (N := ℝ) (e := backE a₂) hT) (sgn (par D) (sumRay (conjOr _ _ e2 r) lineK)))) := by
    rw [glue_sgn, glue_sgn, sgn_sgn, sgn_of_even (Even.add_self _)]; rfl
  rw [s4, ← s3, glue_glue _ (near_ker (N := ℝ) (e := backE a₂) hT) (((near_of_eq e1).trans (near_of_eq e4)).trans (near_ker (N := ℝ) (e := backE a₂) hT)), glue_glue _ nr ((((near_of_eq e1).trans (near_of_eq e4)).trans (near_ker (N := ℝ) (e := backE a₂) hT)).trans nr)]
  refine congrArg (sgn (par D)) (glue_congr _ (near_cols B D) (fun v => ?_) (fun v => ?_) _)
  · exact a₂.apply_symm_apply _
  · exact g₂.apply_symm_apply _

/-- The column of `T`. -/
theorem near_face (he : ∀ x, g₂ (T.1 (a₂.symm (0, x))) = (prodOp (prodOp Tu Tv) Tc).1 x) : Near a₂ g₂ T (colsOp ((g₂ : F →L[ℝ] (F₀ × F₀') × D₁) ∘L T.1 ∘L (a₂.symm : (ℝ × ((E₀ × E₀') × C₁)) →L[ℝ] E) ∘L ContinuousLinearMap.inl ℝ ℝ ((E₀ × E₀') × C₁)) (prodOp (prodOp Tu Tv) Tc)) := by
  refine near_of_eq fun v => ?_
  obtain ⟨⟨s, x⟩, rfl⟩ := a₂.symm.surjective v
  rw [a₂.apply_symm_apply, colsOp_apply, ← he]
  change g₂ (T.1 (a₂.symm (s, 0))) + g₂ (T.1 (a₂.symm (0, x))) = _
  rw [← map_add, ← map_add, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- **The reading of the orientation which satisfies the equation.** -/
theorem IsFaceEquation.read_eq {ic : IsIso Tc} {w : Or T} {ou : Or Tu} {ov : Or Tv} {j : ℕ} (heq : IsFaceEquation a₂ g₂ ic w ou ov j) (he : ∀ x, g₂ (T.1 (a₂.symm (0, x))) = (prodOp (prodOp Tu Tv) Tc).1 x) (hu : 𝒮u.Good Tu) (hv : 𝒮v.Good Tv) (h : (faceStab a₂ g₂ 𝒮u 𝒮v).Good T) :
    Stab.read h w = sgn (j + (par Tu + par Tv + par Tv * par (zeroCK Cu Ku))) (condOr lineK (zeroCKSum (Stab.read hu ou) (Stab.read hv ov))) := by
  obtain ⟨B, nr, h1⟩ := heq
  have hT := restr_floor he
  have hp := Stab.good_prodS hu hv
  have h0 := good_floorStab (C₁ := C₁) (g₂ := g₂) ic hp
  have e2 := conjOp_spec (ContinuousLinearEquiv.refl ℝ ((E₀ × E₀') × C₁)) g₂.symm (prodOp (prodOp Tu Tv) Tc)
  have hpar : Even (par (prodOp (prodOp Tu Tv) Tc) + (par Tu + par Tv)) := by
    rw [par_sum, par_sum, IsIso.par ic, add_zero]; exact Even.add_self _
  have h2 : w = sgn (j + par (prodOp (prodOp Tu Tv) Tc)) (cutOr (N := ℝ) (e := backE a₂) hT lineK (conjOr _ _ e2 (sumRay (sumRay ou ov) (unitOr ic)))) := by
    refine glue_injective nr ?_
    rw [h1, glue_sgn, glue_cutOr nr hT, sgn_sgn]
    exact sgn_congr ⟨j + par (prodOp (prodOp Tu Tv) Tc), by ring⟩ _
  have h3 : conjOr _ _ (conjOp_floor (g₂ := g₂) (prodOp (prodOp Tu Tv) Tc)) (conjOr _ _ e2 (sumRay (sumRay ou ov) (unitOr ic))) = sumRay (sumRay ou ov) (unitOr ic) :=
    (conjOr_conjOr_congr e2 _ (fun _ => rfl) (fun _ => rfl) (fun v => g₂.apply_symm_apply v) _).trans (conjOr_refl _ _)
  have h4 := Stab.read_split floorStab_compat (conjOp_floor (prodOp (prodOp Tu Tv) Tc)) ic h0 hp h3
  have h5 : Stab.read h (cutOr (N := ℝ) (e := backE a₂) hT lineK (conjOr _ _ e2 (sumRay (sumRay ou ov) (unitOr ic)))) = condOr lineK (Stab.read h0 (conjOr _ _ e2 (sumRay (sumRay ou ov) (unitOr ic)))) := Stab.read_extK (N := ℝ) (e := backE a₂) hT lineK h h0 _
  rw [h2, Stab.read_sgn, h5, ← h4, Stab.read_prodS hu hv hp, condOr_sgn, sgn_sgn]
  refine sgn_congr ?_ _
  rw [Nat.even_iff] at hpar ⊢
  omega

/-- **The equation at a face in terms of the readings.** -/
theorem isFaceEquation_iff_read {ic : IsIso Tc} {w : Or T} {ou : Or Tu} {ov : Or Tv} {j : ℕ} (he : ∀ x, g₂ (T.1 (a₂.symm (0, x))) = (prodOp (prodOp Tu Tv) Tc).1 x) (hu : 𝒮u.Good Tu) (hv : 𝒮v.Good Tv) (h : (faceStab a₂ g₂ 𝒮u 𝒮v).Good T) :
    IsFaceEquation a₂ g₂ ic w ou ov j ↔ Stab.read h w = sgn (j + (par Tu + par Tv + par Tv * par (zeroCK Cu Ku))) (condOr lineK (zeroCKSum (Stab.read hu ou) (Stab.read hv ov))) := by
  refine ⟨fun heq => heq.read_eq he hu hv h, fun hr => ?_⟩
  -- the orientation which satisfies the equation
  obtain ⟨w₁, hw₁⟩ : ∃ w₁ : Or T, IsFaceEquation a₂ g₂ ic w₁ ou ov j :=
    ⟨glue (near_face he).symm (sgn j (colsOr _ lineK (sumRay (sumRay ou ov) (unitOr ic)))), _, near_face he, glue_symm_glue (near_face he).symm _⟩
  rwa [(Stab.read_bijective h).1 (hr.trans (hw₁.read_eq he hu hv h).symm)]

/-- **The equation passes to another face with the same readings.** The spaces and the operators over the cylinders may be different; the indices of `T_u`, `T_u'` and of `T_v`, `T_v'` have the same parity. -/
theorem IsFaceEquation.transfer {E₂ F₂ X₀ Y₀ X₀' Y₀' C₂ D₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [CompleteSpace Y₀]
    [NormedAddCommGroup X₀'] [NormedSpace ℝ X₀'] [CompleteSpace X₀'] [NormedAddCommGroup Y₀'] [NormedSpace ℝ Y₀'] [CompleteSpace Y₀'] [NormedAddCommGroup C₂] [NormedSpace ℝ C₂] [CompleteSpace C₂] [NormedAddCommGroup D₂] [NormedSpace ℝ D₂] [CompleteSpace D₂]
    {b₂ : E₂ ≃L[ℝ] (ℝ × ((X₀ × X₀') × C₂))} {k₂ : F₂ ≃L[ℝ] ((Y₀ × Y₀') × D₂)} {S : FredholmOp E₂ F₂} {Su : FredholmOp X₀ Y₀} {Sv : FredholmOp X₀' Y₀'} {Sc : FredholmOp C₂ D₂} {𝒮u' : Stab X₀ Y₀ Cu Ku} {𝒮v' : Stab X₀' Y₀' Cv Kv}
    {ic : IsIso Tc} {ic' : IsIso Sc} {w : Or T} {ou : Or Tu} {ov : Or Tv} {w' : Or S} {ou' : Or Su} {ov' : Or Sv} {j : ℕ} (heq : IsFaceEquation a₂ g₂ ic w ou ov j)
    (he : ∀ x, g₂ (T.1 (a₂.symm (0, x))) = (prodOp (prodOp Tu Tv) Tc).1 x) (hu : 𝒮u.Good Tu) (hv : 𝒮v.Good Tv) (h : (faceStab a₂ g₂ 𝒮u 𝒮v).Good T)
    (he' : ∀ x, k₂ (S.1 (b₂.symm (0, x))) = (prodOp (prodOp Su Sv) Sc).1 x) (hu' : 𝒮u'.Good Su) (hv' : 𝒮v'.Good Sv) (h' : (faceStab b₂ k₂ 𝒮u' 𝒮v').Good S)
    (pu : Even (par Tu + par Su)) (pv : Even (par Tv + par Sv)) (rw' : Stab.read h' w' = Stab.read h w) (ru : Stab.read hu' ou' = Stab.read hu ou) (rv : Stab.read hv' ov' = Stab.read hv ov) : IsFaceEquation b₂ k₂ ic' w' ou' ov' j := by
  refine (isFaceEquation_iff_read he' hu' hv' h').2 ?_
  rw [rw', ru, rv, heq.read_eq he hu hv h]
  refine sgn_congr ?_ _
  have h1 : Even (par Tv * par (zeroCK Cu Ku) + par Sv * par (zeroCK Cu Ku)) := by rw [← add_mul]; exact pv.mul_right _
  rw [Nat.even_iff] at pu pv h1 ⊢
  omega

/-! ## 4. Any stabilization with these columns and conditions -/

section Total

variable {𝒮 : Stab E F (Cu × Cv) ((Ku × Kv) × ℝ)}

/-- **A stabilization with the columns `(c_u, c_v)`, `0` over the cylinders, and with conditions which are `(π_u, π_v)` on `ρ = 0` and `ρ` in the last place** differs from `faceStab` by a triangular change of the conditions. -/
theorem eq_faceStab_mapK (hc : ∀ x, g₂ (𝒮.c x) = ((𝒮u.c x.1, 𝒮v.c x.2), 0)) (hπ : ∀ y, (𝒮.π (a₂.symm (0, y))).1 = (𝒮u.π y.1.1, 𝒮v.π y.1.2)) (hρ : ∀ v, (𝒮.π v).2 = (a₂ v).1) :
    𝒮 = (faceStab a₂ g₂ 𝒮u 𝒮v).mapK (triK (ContinuousLinearEquiv.refl ℝ ℝ) (ContinuousLinearMap.fst ℝ (Ku × Kv) ℝ ∘L 𝒮.π ∘L (a₂.symm : (ℝ × ((E₀ × E₀') × C₁)) →L[ℝ] E) ∘L ContinuousLinearMap.inl ℝ ℝ ((E₀ × E₀') × C₁))) := by
  have h1 : 𝒮.c = (faceStab a₂ g₂ 𝒮u 𝒮v).c := ContinuousLinearMap.ext fun x => (g₂.symm_apply_apply _).symm.trans (congrArg g₂.symm (hc x))
  have h2 : 𝒮.π = ((triK (ContinuousLinearEquiv.refl ℝ ℝ) (ContinuousLinearMap.fst ℝ (Ku × Kv) ℝ ∘L 𝒮.π ∘L (a₂.symm : (ℝ × ((E₀ × E₀') × C₁)) →L[ℝ] E) ∘L ContinuousLinearMap.inl ℝ ℝ ((E₀ × E₀') × C₁)) : ((Ku × Kv) × ℝ) →L[ℝ] ((Ku × Kv) × ℝ)) ∘L (faceStab a₂ g₂ 𝒮u 𝒮v).π) := by
    refine ContinuousLinearMap.ext fun v => Prod.ext ?_ (hρ v)
    obtain ⟨⟨s, y⟩, rfl⟩ := a₂.symm.surjective v
    change (𝒮.π (a₂.symm (s, y))).1 = (𝒮u.π (a₂ (a₂.symm (s, y))).2.1.1, 𝒮v.π (a₂ (a₂.symm (s, y))).2.1.2) + (𝒮.π (a₂.symm ((a₂ (a₂.symm (s, y))).1, 0))).1
    rw [a₂.apply_symm_apply, ← hπ y, ← Prod.fst_add, ← map_add, ← map_add, Prod.mk_add_mk, zero_add, add_zero]
  obtain ⟨c, π⟩ := 𝒮
  exact congrArg₂ Stab.mk h1 h2

/-- The equation at a face in terms of the reading by such a stabilization. -/
theorem isFaceEquation_iff_read_total {ic : IsIso Tc} {w : Or T} {ou : Or Tu} {ov : Or Tv} {j : ℕ} (hc : ∀ x, g₂ (𝒮.c x) = ((𝒮u.c x.1, 𝒮v.c x.2), 0)) (hπ : ∀ y, (𝒮.π (a₂.symm (0, y))).1 = (𝒮u.π y.1.1, 𝒮v.π y.1.2)) (hρ : ∀ v, (𝒮.π v).2 = (a₂ v).1)
    (he : ∀ x, g₂ (T.1 (a₂.symm (0, x))) = (prodOp (prodOp Tu Tv) Tc).1 x) (hu : 𝒮u.Good Tu) (hv : 𝒮v.Good Tv) (h : 𝒮.Good T) :
    IsFaceEquation a₂ g₂ ic w ou ov j ↔ Stab.read h w = sgn (j + (par Tu + par Tv + par Tv * par (zeroCK Cu Ku))) (condOr lineK (zeroCKSum (Stab.read hu ou) (Stab.read hv ov))) := by
  have key : ∀ (𝒮' : Stab E F (Cu × Cv) ((Ku × Kv) × ℝ)) (h' : 𝒮'.Good T), 𝒮' = 𝒮 → Stab.read h' w = Stab.read h w := by rintro _ _ rfl; rfl
  have hf := good_faceStab he ic hu hv
  have e := eq_faceStab_mapK hc hπ hρ
  have hm := (Stab.good_mapK (T := T) (𝒮 := faceStab a₂ g₂ 𝒮u 𝒮v) (triK (ContinuousLinearEquiv.refl ℝ ℝ) (ContinuousLinearMap.fst ℝ (Ku × Kv) ℝ ∘L 𝒮.π ∘L (a₂.symm : (ℝ × ((E₀ × E₀') × C₁)) →L[ℝ] E) ∘L ContinuousLinearMap.inl ℝ ℝ ((E₀ × E₀') × C₁)))).2 hf
  rw [isFaceEquation_iff_read he hu hv hf, ← key _ hm e.symm, Stab.read_mapK_of_det _ (det_triK_pos (by
    rw [show ((ContinuousLinearEquiv.refl ℝ ℝ : ℝ ≃L[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) = LinearMap.id from rfl, LinearMap.det_id]; exact one_pos) _) hf hm]

/-- **The equation passes to another face with the same readings**, for such stabilizations. -/
theorem IsFaceEquation.transfer_total {E₂ F₂ X₀ Y₀ X₀' Y₀' C₂ D₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀] [CompleteSpace Y₀]
    [NormedAddCommGroup X₀'] [NormedSpace ℝ X₀'] [CompleteSpace X₀'] [NormedAddCommGroup Y₀'] [NormedSpace ℝ Y₀'] [CompleteSpace Y₀'] [NormedAddCommGroup C₂] [NormedSpace ℝ C₂] [CompleteSpace C₂] [NormedAddCommGroup D₂] [NormedSpace ℝ D₂] [CompleteSpace D₂]
    {b₂ : E₂ ≃L[ℝ] (ℝ × ((X₀ × X₀') × C₂))} {k₂ : F₂ ≃L[ℝ] ((Y₀ × Y₀') × D₂)} {S : FredholmOp E₂ F₂} {Su : FredholmOp X₀ Y₀} {Sv : FredholmOp X₀' Y₀'} {Sc : FredholmOp C₂ D₂} {𝒮u' : Stab X₀ Y₀ Cu Ku} {𝒮v' : Stab X₀' Y₀' Cv Kv} {𝒮' : Stab E₂ F₂ (Cu × Cv) ((Ku × Kv) × ℝ)}
    {ic : IsIso Tc} {ic' : IsIso Sc} {w : Or T} {ou : Or Tu} {ov : Or Tv} {w' : Or S} {ou' : Or Su} {ov' : Or Sv} {j : ℕ} (heq : IsFaceEquation a₂ g₂ ic w ou ov j)
    (hc : ∀ x, g₂ (𝒮.c x) = ((𝒮u.c x.1, 𝒮v.c x.2), 0)) (hπ : ∀ y, (𝒮.π (a₂.symm (0, y))).1 = (𝒮u.π y.1.1, 𝒮v.π y.1.2)) (hρ : ∀ v, (𝒮.π v).2 = (a₂ v).1) (he : ∀ x, g₂ (T.1 (a₂.symm (0, x))) = (prodOp (prodOp Tu Tv) Tc).1 x) (hu : 𝒮u.Good Tu) (hv : 𝒮v.Good Tv) (h : 𝒮.Good T)
    (hc' : ∀ x, k₂ (𝒮'.c x) = ((𝒮u'.c x.1, 𝒮v'.c x.2), 0)) (hπ' : ∀ y, (𝒮'.π (b₂.symm (0, y))).1 = (𝒮u'.π y.1.1, 𝒮v'.π y.1.2)) (hρ' : ∀ v, (𝒮'.π v).2 = (b₂ v).1) (he' : ∀ x, k₂ (S.1 (b₂.symm (0, x))) = (prodOp (prodOp Su Sv) Sc).1 x) (hu' : 𝒮u'.Good Su) (hv' : 𝒮v'.Good Sv) (h' : 𝒮'.Good S)
    (pu : Even (par Tu + par Su)) (pv : Even (par Tv + par Sv)) (rw' : Stab.read h' w' = Stab.read h w) (ru : Stab.read hu' ou' = Stab.read hu ou) (rv : Stab.read hv' ov' = Stab.read hv ov) : IsFaceEquation b₂ k₂ ic' w' ou' ov' j := by
  refine (isFaceEquation_iff_read_total hc' hπ' hρ' he' hu' hv' h').2 ?_
  rw [rw', ru, rv, (isFaceEquation_iff_read_total hc hπ hρ he hu hv h).1 heq]
  refine sgn_congr ?_ _
  have h1 : Even (par Tv * par (zeroCK Cu Ku) + par Sv * par (zeroCK Cu Ku)) := by rw [← add_mul]; exact pv.mul_right _
  rw [Nat.even_iff] at pu pv h1 ⊢
  omega

end Total

end SFT.Orientation
