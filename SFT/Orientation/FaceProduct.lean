import SFT.Orientation.BlockKernel

/-!
# The orientation at a face and the orientations of the two curves

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (math/0010059), §1.8.

A floor of the building consists of a curve and of trivial cylinders, and the operators of the cylinders are isomorphisms. The orientation at the building is given by the parameter `h` and the two floors; it is brought here to the order parameter, upper curve, lower curve, cylinders.

* `glue_mid`: `(o_u ⊕ c_u) ⊕ (o_v ⊕ c_v) = (-1)^{ind C_u ind T_v} (o_u ⊕ o_v) ⊕ (c_u ⊕ c_v)`.
* **`glue_floors`**: if `w = (-1)^e h ∧ (o₂ ⊕ o₁)`, `o₂ = (-1)^{k_u} o_u ⊕ 1`, `o₁ = (-1)^{k_v} o_v ⊕ 1`, then `w = (-1)^{e + k_u + k_v} h ∧ ((o_u ⊕ o_v) ⊕ 1)`.
* **`tr_face`**: the orientation of an operator in block form over the face, for any indices: the sign is `(-1)^{e + k_u + k_v + i_u + i_v}`, the frame `(k, a_u, a_v)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm

noncomputable section

namespace SFT.Orientation

variable {E F L₂ F₂ L₁ F₁ E₀ F₀ E₀' F₀' C D C' D' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup L₂] [NormedSpace ℝ L₂] [CompleteSpace L₂] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [CompleteSpace F₂]
  [NormedAddCommGroup L₁] [NormedSpace ℝ L₁] [CompleteSpace L₁] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [CompleteSpace F₁] [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [CompleteSpace E₀] [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [CompleteSpace F₀]
  [NormedAddCommGroup E₀'] [NormedSpace ℝ E₀'] [CompleteSpace E₀'] [NormedAddCommGroup F₀'] [NormedSpace ℝ F₀'] [CompleteSpace F₀'] [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup C'] [NormedSpace ℝ C'] [CompleteSpace C'] [NormedAddCommGroup D'] [NormedSpace ℝ D'] [CompleteSpace D']

variable (Tu : FredholmOp E₀ F₀) (Cu : FredholmOp C D) (Tv : FredholmOp E₀' F₀') (Cv : FredholmOp C' D')

theorem near_mid : Near (ContinuousLinearEquiv.prodProdProdComm ℝ E₀ C E₀' C') (ContinuousLinearEquiv.prodProdProdComm ℝ F₀ D F₀' D') (prodOp (prodOp Tu Cu) (prodOp Tv Cv)) (prodOp (prodOp Tu Tv) (prodOp Cu Cv)) := near_of_eq fun _ => rfl

variable {Tu Cu Tv Cv}

/-- The two operators in the middle are exchanged. -/
theorem glue_mid (ou : Or Tu) (cu : Or Cu) (ov : Or Tv) (cv : Or Cv) : glue (near_mid Tu Cu Tv Cv) (sumRay (sumRay ou cu) (sumRay ov cv)) = sgn (par Cu * par Tv) (sumRay (sumRay ou ov) (sumRay cu cv)) := by
  have as1 : ∀ v, (prodOp Tu (prodOp Cu (prodOp Tv Cv))).1 (ContinuousLinearEquiv.prodAssoc ℝ E₀ C (E₀' × C') v) = ContinuousLinearEquiv.prodAssoc ℝ F₀ D (F₀' × D') ((prodOp (prodOp Tu Cu) (prodOp Tv Cv)).1 v) := fun _ => rfl
  have as2 : ∀ v, (prodOp Cu (prodOp Tv Cv)).1 (ContinuousLinearEquiv.prodAssoc ℝ C E₀' C' v) = ContinuousLinearEquiv.prodAssoc ℝ D F₀' D' ((prodOp (prodOp Cu Tv) Cv).1 v) := fun _ => rfl
  have as3 : ∀ v, (prodOp Tv (prodOp Cu Cv)).1 (ContinuousLinearEquiv.prodAssoc ℝ E₀' C C' v) = ContinuousLinearEquiv.prodAssoc ℝ F₀' D D' ((prodOp (prodOp Tv Cu) Cv).1 v) := fun _ => rfl
  have as4 : ∀ v, (prodOp Tu (prodOp Tv (prodOp Cu Cv))).1 (ContinuousLinearEquiv.prodAssoc ℝ E₀ E₀' (C × C') v) = ContinuousLinearEquiv.prodAssoc ℝ F₀ F₀' (D × D') ((prodOp (prodOp Tu Tv) (prodOp Cu Cv)).1 v) := fun _ => rfl
  have sw : ∀ v, (prodOp Tv Cu).1 (ContinuousLinearEquiv.prodComm ℝ C E₀' v) = ContinuousLinearEquiv.prodComm ℝ D F₀' ((prodOp Cu Tv).1 v) := fun _ => rfl
  have n1 := near_of_eq as1
  have n2 := near_of_eq as2
  have n3 := near_of_eq as3
  have n4 := near_of_eq as4
  have ns := near_of_eq sw
  have m1 := ns.sum (near_id Cv)
  have m2 := m1.trans n3
  have m3 := n2.symm.trans m2
  have m4 := (near_id Tu).sum m3
  have h1 : glue m3 (sumRay cu (sumRay ov cv)) = sgn (par Cu * par Tv) (sumRay ov (sumRay cu cv)) := by
    have e1 : sumRay cu (sumRay ov cv) = glue n2 (sumRay (sumRay cu ov) cv) := by rw [glue_eq_conjOr n2 as2, sumRay_assoc]
    rw [← glue_glue n2.symm m2 m3, e1, glue_symm_glue, ← glue_glue m1 n3 m2, glue_sum ns (near_id Cv), glue_refl, glue_eq_conjOr ns sw, sumRay_swap, sumRay_sgn_left, glue_sgn, glue_eq_conjOr n3 as3, sumRay_assoc]
  refine glue_injective n4 ?_
  rw [glue_sgn, glue_eq_conjOr n4 as4 (sumRay (sumRay ou ov) (sumRay cu cv)), sumRay_assoc, ← sumRay_sgn_right, ← h1]
  have h2 := glue_sum (near_id Tu) m3 m4 ou (sumRay cu (sumRay ov cv))
  rw [glue_refl] at h2
  have h3 : sumRay ou (sumRay cu (sumRay ov cv)) = glue n1 (sumRay (sumRay ou cu) (sumRay ov cv)) := by rw [glue_eq_conjOr n1 as1, sumRay_assoc]
  rw [← h2, h3, glue_glue n1 m4 (n1.trans m4), glue_glue (near_mid Tu Cu Tv Cv) n4 ((near_mid Tu Cu Tv Cv).trans n4)]
  exact glue_congr _ _ (fun _ => rfl) (fun _ => rfl) _

/-! ## The two floors -/

variable {T S : FredholmOp E F} {S₂ : FredholmOp L₂ F₂} {S₁ : FredholmOp L₁ F₁} {s : E ≃L[ℝ] (ℝ × (L₂ × L₁))} {sF : F ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))} {Au : L₂ ≃L[ℝ] (E₀ × C)} {Gu : F₂ ≃L[ℝ] (F₀ × D)} {Av : L₁ ≃L[ℝ] (E₀' × C')} {Gv : F₁ ≃L[ℝ] (F₀' × D')}

/-- The domain: parameter, upper curve, lower curve, cylinders. -/
def faceE (s : E ≃L[ℝ] (ℝ × (L₂ × L₁))) (Au : L₂ ≃L[ℝ] (E₀ × C)) (Av : L₁ ≃L[ℝ] (E₀' × C')) : E ≃L[ℝ] (ℝ × ((E₀ × E₀') × (C × C'))) :=
  (s.trans ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr ((Au.prodCongr Av).trans (ContinuousLinearEquiv.prodProdProdComm ℝ E₀ C E₀' C')))).trans (ContinuousLinearEquiv.refl ℝ (ℝ × ((E₀ × E₀') × (C × C'))))

/-- The values in the same order. -/
def faceF (sF : F ≃L[ℝ] (PUnit.{1} × (F₂ × F₁))) (Gu : F₂ ≃L[ℝ] (F₀ × D)) (Gv : F₁ ≃L[ℝ] (F₀' × D')) : F ≃L[ℝ] ((F₀ × F₀') × (D × D')) :=
  (sF.trans ((ContinuousLinearEquiv.refl ℝ PUnit.{1}).prodCongr ((Gu.prodCongr Gv).trans (ContinuousLinearEquiv.prodProdProdComm ℝ F₀ D F₀' D')))).trans (punitE ((F₀ × F₀') × (D × D'))).symm

theorem near_floors (n : Near s sF T (prodOp (zK ℝ) (prodOp S₂ S₁))) (hu : Near Au Gu S₂ (prodOp Tu Cu)) (hv : Near Av Gv S₁ (prodOp Tv Cv)) (B : ℝ →L[ℝ] (F₀ × F₀') × (D × D')) :
    Near (faceE s Au Av) (faceF sF Gu Gv) T (colsOp B (prodOp (prodOp Tu Tv) (prodOp Cu Cv))) := by
  have m2 := (hu.sum hv).trans (near_mid Tu Cu Tv Cv)
  have m3 := (near_id (zK ℝ)).sum m2
  have m4 := near_cols B (prodOp (prodOp Tu Tv) (prodOp Cu Cv))
  exact (n.trans m3).trans m4

/-- **The orientation at the building in the order parameter, curves, cylinders.** The cylinders give no sign, since their operators are isomorphisms. -/
theorem glue_floors (n : Near s sF T (prodOp (zK ℝ) (prodOp S₂ S₁))) (hu : Near Au Gu S₂ (prodOp Tu Cu)) (hv : Near Av Gv S₁ (prodOp Tv Cv)) (B : ℝ →L[ℝ] (F₀ × F₀') × (D × D')) (iu : IsIso Cu) (iv : IsIso Cv)
    {w : Or T} {o₂ : Or S₂} {o₁ : Or S₁} {ou : Or Tu} {ov : Or Tv} {e ku kv : ℕ} (hw : glue n w = sgn e (sumRay lineK (sumRay o₂ o₁))) (h₂ : glue hu o₂ = sgn ku (sumRay ou (unitOr iu))) (h₁ : glue hv o₁ = sgn kv (sumRay ov (unitOr iv))) :
    glue (near_floors n hu hv B) w = sgn (e + (ku + kv)) (colsOr B lineK (sumRay (sumRay ou ov) (unitOr (iu.sum iv)))) := by
  have m1 := hu.sum hv
  have m2 := m1.trans (near_mid Tu Cu Tv Cv)
  have m3 := (near_id (zK ℝ)).sum m2
  have m4 := near_cols B (prodOp (prodOp Tu Tv) (prodOp Cu Cv))
  have h : glue m2 (sumRay o₂ o₁) = sgn (ku + kv) (sumRay (sumRay ou ov) (unitOr (iu.sum iv))) := by
    rw [← glue_glue m1 (near_mid Tu Cu Tv Cv) m2, glue_sum hu hv, h₂, h₁, sumRay_sgn_left, sumRay_sgn_right, sgn_sgn, glue_sgn, glue_mid, iu.par, zero_mul, sgn_of_even Even.zero, sumRay_unitOr iu iv]
  have h' := glue_sum (near_id (zK ℝ)) m2 m3 lineK (sumRay o₂ o₁)
  rw [glue_refl, h, sumRay_sgn_right] at h'
  have h'' : glue m4 (glue m3 (glue n w)) = sgn (e + (ku + kv)) (colsOr B lineK (sumRay (sumRay ou ov) (unitOr (iu.sum iv)))) := by
    rw [hw, glue_sgn, h', glue_sgn, glue_sgn, sgn_sgn]; rfl
  rw [← h'', glue_glue n m3 (n.trans m3), glue_glue (n.trans m3) m4 ((n.trans m3).trans m4)]
  rfl

variable {Lu : FredholmOp E₀ F₀} {Lv : FredholmOp E₀' F₀'} {Lc : FredholmOp (C × C') (D × D')} {B : ℝ →L[ℝ] (F₀ × F₀') × (D × D')}

/-- **The orientation of an operator at a face.** Let the orientation `w` of the reference operator `T` be `(-1)^e h ∧ (o₂ ⊕ o₁)` for the two floors, and let `o₂ = (-1)^{k_u} o_u ⊕ 1`, `o₁ = (-1)^{k_v} o_v ⊕ 1` for the curves and their cylinders. Let `S` differ from `T` by a compact operator and be in block form with operators `L_u`, `L_v` which are onto,
and the same operator over the cylinders. If the orientations of `L_u`, `L_v` are the frames `a_u`, `a_v` up to `(-1)^{i_u}`, `(-1)^{i_v}`, then the orientation of `S` is `(-1)^{e + k_u + k_v + i_u + i_v}` times the frame `(k, a_u, a_v)`, `h(k) > 0`. -/
theorem tr_face (n : Near s sF T (prodOp (zK ℝ) (prodOp S₂ S₁))) (hu : Near Au Gu S₂ (prodOp Tu Cu)) (hv : Near Av Gv S₁ (prodOp Tv Cv)) (iu : IsIso Cu) (iv : IsIso Cv) {w : Or T} {o₂ : Or S₂} {o₁ : Or S₁} {ou : Or Tu} {ov : Or Tv} {e ku kv : ℕ}
    (hw : glue n w = sgn e (sumRay lineK (sumRay o₂ o₁))) (h₂ : glue hu o₂ = sgn ku (sumRay ou (unitOr iu))) (h₁ : glue hv o₁ = sgn kv (sumRay ov (unitOr iv)))
    (su : Function.Surjective Lu.1) (sv : Function.Surjective Lv.1) (cu : Cpt Tu Lu) (cv : Cpt Tv Lv) (cS : Cpt T S) (hS : ∀ x, (colsOp B (prodOp (prodOp Lu Lv) (prodOp Cu Cv))).1 (faceE s Au Av x) = faceF sF Gu Gv (S.1 x)) (hs : Function.Surjective S.1)
    {nu nv ju jv : ℕ} {au : Fin nu → Ker Lu} (hau : LinearIndependent ℝ au) (hnu : nu = finrank ℝ (Ker Lu)) (hou : tr cu ou = sgn ju (kerOr su hau hnu)) {av : Fin nv → Ker Lv} (hav : LinearIndependent ℝ av) (hnv : nv = finrank ℝ (Ker Lv)) (hov : tr cv ov = sgn jv (kerOr sv hav hnv))
    {b : Fin (1 + (nu + nv)) → Ker S} (hb : LinearIndependent ℝ b) (hm : 1 + (nu + nv) = finrank ℝ (Ker S)) (hpos : 0 < (faceE s Au Av (b (Fin.castAdd (nu + nv) 0)).1).1) (e₁ : ∀ i, faceE s Au Av (b (Fin.natAdd 1 (Fin.castAdd nv i))).1 = (0, (((au i).1, 0), 0)))
    (e₂ : ∀ i, faceE s Au Av (b (Fin.natAdd 1 (Fin.natAdd nu i))).1 = (0, ((0, (av i).1), 0))) : tr cS w = sgn (e + (ku + kv) + (ju + jv)) (kerOr hs hb hm) :=
  tr_block_frame su sv (iu.sum iv) cu cv (Cpt.refl _) (tr_self _ _) cS (near_floors n hu hv 0) (glue_floors n hu hv 0 iu iv hw h₂ h₁) hS hs hau hnu hou hav hnv hov hb hm hpos e₁ e₂

end SFT.Orientation
