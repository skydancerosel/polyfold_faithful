import SFT.Orientation.ComplexPart
import SFT.Orientation.ConstraintPoints

/-!
# Complex orientations of sums and of vector spaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory*, §6.5.

* **`sumRay_cxOr`**: the sum of the complex orientations of two complex linear Fredholm operators is the complex orientation of the sum.
* `vcx J`: the complex orientation of a finite-dimensional space `(V, J)`, as an orientation of `V → 0`. It is preserved by complex linear isomorphisms (`conjOr_vcx`), and `vcx J ⊕ vcx J' = vcx (J ⊕ J')` (`sumK_vcx`).
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Module TensorProduct Polyfold Topology Filter SFT.Fredholm

noncomputable section

namespace SFT.Orientation

/-! ## 1. Real families of complex families -/

section Families

variable {V V' U : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V'] [AddCommGroup U] [Module ℝ U]

theorem append_re {J : Module.End ℝ V} {J' : Module.End ℝ V'} {I : Module.End ℝ U} {f : V →ₗ[ℝ] U} {g : V' →ₗ[ℝ] U} (hf : ∀ v, f (J v) = I (f v)) (hg : ∀ v, g (J' v) = I (g v)) {n n' : ℕ} (a : Fin n → V) (a' : Fin n' → V')
    (h : n * 2 + n' * 2 = (n + n') * 2) : Fin.append (f ∘ GWMemoir.p1orcRe J a) (g ∘ GWMemoir.p1orcRe J' a') = GWMemoir.p1orcRe I (Fin.append (f ∘ a) (g ∘ a')) ∘ Fin.cast h := by
  have pf : ∀ (k : ℕ) v, f ((J ^ k) v) = (I ^ k) (f v) := fun k => by
    induction k with
    | zero => intro v; rfl
    | succ k ih => intro v; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, hf]
  have pg : ∀ (k : ℕ) v, g ((J' ^ k) v) = (I ^ k) (g v) := fun k => by
    induction k with
    | zero => intro v; rfl
    | succ k ih => intro v; rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, hg]
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective i
    have e : Fin.cast h (Fin.castAdd (n' * 2) (finProdFinEquiv (j, k))) = finProdFinEquiv (Fin.castAdd n' j, k) := Fin.ext (by simp [finProdFinEquiv])
    rw [Fin.append_left, Function.comp_apply, Function.comp_apply, e, GWMemoir.p1orcRe_apply, GWMemoir.p1orcRe_apply, Fin.append_left, Function.comp_apply, pf]
  · obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective i
    have e : Fin.cast h (Fin.natAdd (n * 2) (finProdFinEquiv (j, k))) = finProdFinEquiv (Fin.natAdd n j, k) := Fin.ext (by simp [finProdFinEquiv]; ring)
    rw [Fin.append_right, Function.comp_apply, Function.comp_apply, e, GWMemoir.p1orcRe_apply, GWMemoir.p1orcRe_apply, Fin.append_right, Function.comp_apply, pg]

end Families

/-! ## 2. The sum of complex orientations -/

section Sum

variable {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
variable {JE : E →L[ℝ] E} {JF : F →L[ℝ] F} {JE' : E' →L[ℝ] E'} {JF' : F' →L[ℝ] F'} {T : FredholmOp E F} {S : FredholmOp E' F'}

theorem vec_cast {n l n' l' : ℕ} (h : n = n') (h' : l = l') (a : Fin n' → Ker T) (d : Fin l' → Coker T) (hn) (hl) (hn') (hl') : vec T (a ∘ Fin.cast h) hn (d ∘ Fin.cast h') hl = vec T a hn' d hl' := by subst h h'; rfl

theorem prodJ_sq' (hJE : ∀ v, JE (JE v) = -v) (hJE' : ∀ v, JE' (JE' v) = -v) (v : E × E') : JE.prodMap JE' (JE.prodMap JE' v) = -v := Prod.ext (hJE _) (hJE' _)

theorem prodOp_J (hT : ∀ v, T.1 (JE v) = JF (T.1 v)) (hS : ∀ v, S.1 (JE' v) = JF' (S.1 v)) (v : E × E') : (prodOp T S).1 (JE.prodMap JE' v) = JF.prodMap JF' ((prodOp T S).1 v) := Prod.ext (hT _) (hS _)

/-- **The sum of the complex orientations** is the complex orientation of the sum. -/
theorem sumRay_cxOr (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v) (hT : ∀ v, T.1 (JE v) = JF (T.1 v)) (hJE' : ∀ v, JE' (JE' v) = -v) (hJF' : ∀ v, JF' (JF' v) = -v) (hS : ∀ v, S.1 (JE' v) = JF' (S.1 v)) :
    sumRay (cxOr hJE hJF hT) (cxOr hJE' hJF' hS) = cxOr (prodJ_sq' hJE hJE') (prodJ_sq' hJF hJF') (prodOp_J hT hS) := by
  let kT := GWMemoir.p1orcKerJ (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F)) (T.1 : E →ₗ[ℝ] F) hT
  let cT := GWMemoir.p1orcCokJ (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F)) (T.1 : E →ₗ[ℝ] F) hT
  let kS := GWMemoir.p1orcKerJ (JE := (JE' : E' →ₗ[ℝ] E')) (JF := (JF' : F' →ₗ[ℝ] F')) (S.1 : E' →ₗ[ℝ] F') hS
  let cS := GWMemoir.p1orcCokJ (JE := (JE' : E' →ₗ[ℝ] E')) (JF := (JF' : F' →ₗ[ℝ] F')) (S.1 : E' →ₗ[ℝ] F') hS
  obtain ⟨n, a, ha⟩ := GWMemoir.p1orc_exists_basis (GWMemoir.p1orcKerJ_sq (T.1 : E →ₗ[ℝ] F) hT (GWMemoir.p1ord_sq hJE))
  obtain ⟨l, d, hd⟩ := GWMemoir.p1orc_exists_basis (GWMemoir.p1orcCokJ_sq (T.1 : E →ₗ[ℝ] F) hT (GWMemoir.p1ord_sq hJF))
  obtain ⟨n', a', ha'⟩ := GWMemoir.p1orc_exists_basis (GWMemoir.p1orcKerJ_sq (S.1 : E' →ₗ[ℝ] F') hS (GWMemoir.p1ord_sq hJE'))
  obtain ⟨l', d', hd'⟩ := GWMemoir.p1orc_exists_basis (GWMemoir.p1orcCokJ_sq (S.1 : E' →ₗ[ℝ] F') hS (GWMemoir.p1ord_sq hJF'))
  let kP := GWMemoir.p1orcKerJ (JE := ((JE.prodMap JE' : E × E' →L[ℝ] E × E') : E × E' →ₗ[ℝ] E × E')) (JF := ((JF.prodMap JF' : F × F' →L[ℝ] F × F') : F × F' →ₗ[ℝ] F × F')) ((prodOp T S).1 : E × E' →ₗ[ℝ] F × F') (prodOp_J hT hS)
  let cP := GWMemoir.p1orcCokJ (JE := ((JE.prodMap JE' : E × E' →L[ℝ] E × E') : E × E' →ₗ[ℝ] E × E')) (JF := ((JF.prodMap JF' : F × F' →L[ℝ] F × F') : F × F' →ₗ[ℝ] F × F')) ((prodOp T S).1 : E × E' →ₗ[ℝ] F × F') (prodOp_J hT hS)
  have e1 := append_re (J := kT) (J' := kS) (I := kP) (f := kerInl T.1 S.1) (g := kerInr T.1 S.1) (fun v => Subtype.ext (Prod.ext rfl (map_zero JE').symm)) (fun v => Subtype.ext (Prod.ext (map_zero JE).symm rfl)) a a' (add_mul n n' 2).symm
  have e2 := append_re (J := cT) (J' := cS) (I := cP) (f := cokerInl T.1 S.1) (g := cokerInr T.1 S.1)
    (fun v => by obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v; exact congrArg Submodule.Quotient.mk (Prod.ext rfl (map_zero JF').symm))
    (fun v => by obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ v; exact congrArg Submodule.Quotient.mk (Prod.ext (map_zero JF).symm rfl)) d d' (add_mul l l' 2).symm
  have h1 : n * 2 + n' * 2 = finrank ℝ (Ker (prodOp T S)) := by rw [← kerSum_finrank, ← ha.2, ← ha'.2]
  have h2 : l * 2 + l' * 2 = finrank ℝ (Coker (prodOp T S)) := by rw [← cokerSum_finrank, ← hd.2, ← hd'.2]
  have key := vecSum_vec ha.1 ha.2 hd.1 hd.2 ha'.1 ha'.2 hd'.1 hd'.2 h1 h2
  have hs : (-1 : ℝ) ^ (l * 2 * (n' * 2 + l' * 2)) = 1 := Even.neg_one_pow ((even_two.mul_left l).mul_right _)
  rw [hs, one_smul] at key
  have key2 : vecSum (vec T (GWMemoir.p1orcRe kT a) ha.2 (GWMemoir.p1orcRe cT d) hd.2) (vec S (GWMemoir.p1orcRe kS a') ha'.2 (GWMemoir.p1orcRe cS d') hd'.2) =
      vec (prodOp T S) (GWMemoir.p1orcRe kP (Fin.append (kerInl T.1 S.1 ∘ a) (kerInr T.1 S.1 ∘ a'))) ((add_mul n n' 2).trans h1) (GWMemoir.p1orcRe cP (Fin.append (cokerInl T.1 S.1 ∘ d) (cokerInr T.1 S.1 ∘ d'))) ((add_mul l l' 2).trans h2) :=
    key.trans ((vec_congr e1 e2 _ ((add_mul n n' 2).symm ▸ h1) _ ((add_mul l l' 2).symm ▸ h2)).trans (vec_cast _ _ _ _ _ _ _ _))
  have b1 : GWMemoir.P1orcBasis kP (Fin.append (kerInl T.1 S.1 ∘ a) (kerInr T.1 S.1 ∘ a')) := by
    refine ⟨?_, (add_mul n n' 2).trans h1⟩
    have := (congrArg (fun v => LinearIndependent ℝ v) e1).mp (linearIndependent_kerIn T.1 S.1 ha.1 ha'.1)
    exact (linearIndependent_equiv (finCongr (add_mul n n' 2).symm)).1 this
  have b2 : GWMemoir.P1orcBasis cP (Fin.append (cokerInl T.1 S.1 ∘ d) (cokerInr T.1 S.1 ∘ d')) := by
    refine ⟨?_, (add_mul l l' 2).trans h2⟩
    have := (congrArg (fun v => LinearIndependent ℝ v) e2).mp (linearIndependent_cokerIn T.1 S.1 hd.1 hd'.1)
    exact (linearIndependent_equiv (finCongr (add_mul l l' 2).symm)).1 this
  have r1 := GWMemoir.p1ordDet_eq hJE hJF T.1 hT ha hd
  have r2 := GWMemoir.p1ordDet_eq hJE' hJF' S.1 hS ha' hd'
  have r3 := GWMemoir.p1ordDet_eq (prodJ_sq' hJE hJE') (prodJ_sq' hJF hJF') (prodOp T S).1 (prodOp_J hT hS) b1 b2
  refine (congrArg₂ sumRay (show cxOr hJE hJF hT = _ from r1) (show cxOr hJE' hJF' hS = _ from r2)).trans ?_
  refine (sumRay_ray _ _).trans (Eq.trans ?_ (show cxOr (prodJ_sq' hJE hJE') (prodJ_sq' hJF hJF') (prodOp_J hT hS) = _ from r3).symm)
  exact ray_congr key2 _ _

end Sum

/-! ## 3. The complex orientation of a vector space -/

section Space

variable {V V' K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V'] [CompleteSpace V'] [NormedAddCommGroup K] [NormedSpace ℝ K]
  [FiniteDimensional ℝ K] [CompleteSpace K]
variable {J : V →L[ℝ] V} {J' : V' →L[ℝ] V'} {JK : K →L[ℝ] K}

/-- **The complex orientation of `(V, J)`.** -/
def vcx (hJ : ∀ v, J (J v) = -v) : Or (zK V) := cxOr (JF := (0 : PUnit.{1} →L[ℝ] PUnit.{1})) hJ (fun _ => rfl) fun _ => rfl

/-- **Complex linear isomorphisms preserve it.** -/
theorem conjOr_vcx (hJ : ∀ v, J (J v) = -v) (hJ' : ∀ v, J' (J' v) = -v) (a : V ≃L[ℝ] V') (ha : ∀ v, a (J v) = J' (a v)) (h : ∀ v, (zK V').1 (a v) = ContinuousLinearEquiv.refl ℝ PUnit.{1} ((zK V).1 v)) :
    conjOr a (ContinuousLinearEquiv.refl ℝ PUnit.{1}) h (vcx hJ) = vcx hJ' := by
  rw [← glue_eq_conjOr (near_of_eq h) h]
  exact glue_complex _ hJ (fun _ => rfl) hJ' (fun _ => rfl) _ _ ha fun _ => rfl

/-- **The sum of the complex orientations of two spaces.** -/
theorem sumK_vcx (hK : ∀ v, JK (JK v) = -v) (hJ : ∀ v, J (J v) = -v) : sumK (vcx hK) (vcx hJ) = vcx (J := JK.prodMap J) (prodJ_sq' hK hJ) := by
  rw [sumK, vcx, vcx, sumRay_cxOr, ← glue_eq_conjOr (near_of_eq sumK_spec') sumK_spec']
  exact glue_complex _ _ _ _ (fun _ => rfl) _ _ (fun _ => rfl) fun _ => rfl

end Space

end SFT.Orientation
