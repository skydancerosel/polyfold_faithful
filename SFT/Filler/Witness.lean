import SFT.Filler.FilledVersion
import SFT.Fredholm.Examples

/-!
# The statement (F) from the asymptotic operator, and an example

* **`isoAt_of_loop`**: let `V` be a Euclidean space with an orthonormal basis `b`, a complex structure `J`, a symmetric smooth loop `S`, and let
  `k_i` be a basis of `ker A`, `A = -J ∂_t - S`.  If at the parameter `p` the entries of `Jx`, `Sx`, `Xx` are the coordinates of `J`, `S`, `k_i`,
  and if `0` is the only point of `σ(A)` in `[-δ_m, δ_m]`, for every `m`, then `N.IsoAt p` holds.  This is `SFT.Fredholm.dAnti_bijective`.
* **`exData`**, **`exists_exData_isoAt`**: `ℂ` with `J = i`, `S = 0`, `X = Y = 1` and `a(p) = p`, `|p| < 1/4`: `NeckData` and (F) have an
  example, with a sequence of weights; hence `exists_spliceFiller`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.Neck GWMemoir.NeckNeg SFT.Orbit SFT.Fredholm

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

lemma val_finsum_ae {k : ℕ} {d : ℝ} {hd : 0 ≤ d} {α : Type} [Fintype α] (f : α → H k hd) :
    H.val (∑ i, f i) =ᵐ[cyl] fun y => ∑ i, H.val (f i) y := by
  classical
  suffices h : ∀ s : Finset α, H.val (∑ i ∈ s, f i) =ᵐ[cyl] fun y => ∑ i ∈ s, H.val (f i) y from h _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := val_smul_ae (0 : ℝ) (0 : H k hd)
    rw [zero_smul] at h
    filter_upwards [h] with y hy
    exact hy.trans (zero_smul ℝ _)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [val_add_ae (f a) (∑ i ∈ s, f i), ih] with y h1 h2
    rw [h1, h2]

lemma val_neg_ae {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (u : H k hd) : H.val (-u) =ᵐ[cyl] fun y => -H.val u y := by
  have h := val_smul_ae (-1 : ℝ) u
  rw [neg_one_smul] at h
  filter_upwards [h] with y hy
  exact hy.trans (neg_one_smul ℝ _)

section Loop

variable {κ : Type} [Fintype κ] [DecidableEq κ] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ V)
  {J : ComplexStr V} {S : C(S¹, V →L[ℝ] V)} (N : NeckData P (Fin n) κ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} (h0 : 0 < δ 0) (hmono : StrictMono δ)
  {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The statement (F) from the asymptotic operator**, in a unitary frame in which `J` is constant. -/
theorem isoAt_of_loop (hS : IsSymm S) (hs : IsLoopSmooth S) (hspec : ∀ m, ∀ μ ∈ specSet (asymOp J S), |μ| ≤ δ m → μ = 0)
    (K : Basis κ ℝ (kerLoops J S)) {p : P} (eJ : ∀ i j t, N.Jx.B i j (p, t) = matJ b J i j)
    (eS : ∀ i j t, N.Sx.B i j (p, t) = ⟪b i, S (t : S¹) (b j)⟫) (eX : ∀ i j t, N.Xx.B i j (p, t) = ⟪b i, (K j : C(S¹, V)) (t : S¹)⟫) :
    N.IsoAt hℓ δ h0.le hmono hβ p := fun m => by
  have hd : 0 < δ m := h0.trans_le (hmono.monotone (Nat.zero_le m))
  have hk : 2 ≤ ℓ + m := by omega
  -- the change of the notation for the level
  let I : (Fin n → H (ℓ + 1 + m) hd.le) → (Fin n → H (ℓ + m + 1) hd.le) := fun u i =>
    inclH hd.le hd.le (by omega : ℓ + m + 1 ≤ ℓ + 1 + m) le_rfl (u i)
  have hI : Function.Bijective I := Function.bijective_iff_has_inverse.2 ⟨fun u i =>
    inclH hd.le hd.le (by omega : ℓ + 1 + m ≤ ℓ + m + 1) le_rfl (u i), fun u => funext fun i => H_ext (ae_of_all _ fun _ => rfl),
    fun u => funext fun i => H_ext (ae_of_all _ fun _ => rfl)⟩
  have hB := dAnti_bijective (m := ℓ + m) (hδ := hd.le) (b := b) hd (hspec m) hS hs hβ
  have hE := hB.comp (hI.prodMap K.equivFun.symm.bijective)
  convert hE using 1
  funext ⟨u, c⟩
  funext i
  have e1 : dAnti b J (ℓ + m) hd.le hS hs hβ (I u, K.equivFun.symm c) i =
      dsH (ℓ + m) hd.le (I u i) + ∑ l, (matJ b J i l • dtH (ℓ + m) hd.le (I u l) +
        mulF (ℓ + m) hd.le (matS b S i l) (isCoef_matS hs i l) (lowH (ℓ + m) hd.le (I u l))) +
          kerL b J (ℓ + m) hd.le hs hβ (-K.equivFun.symm c - K.equivFun.symm c) i := by
    rw [dAnti_apply, dConst_apply, dOpC_apply, Pi.add_apply, dOp_apply, tOp_apply]
  refine Eq.trans ?_ e1.symm
  change dsC ℓ m hd.le (u i) + (mulT hk N.Jx p (fun l => dtC ℓ m hd.le (u l)) i + mulT hk N.Sx p (fun l => inC ℓ m hd.le (u l)) i) -
    mulT hk N.Xx p (fun j => (2 * c j) • bump hβ 0 (ℓ + m) hd.le) i = _
  refine (add_sub_assoc _ _ _).trans (Eq.trans ?_ (add_assoc _ _ _).symm)
  refine congrArg (dsC ℓ m hd.le (u i) + ·) ?_
  rw [Finset.sum_add_distrib, sub_eq_add_neg]
  congr 1
  · congr 1
    · refine H_ext ?_
      have a1 : ∀ᵐ y ∂cyl, ∀ l, H.val (matJ b J i l • dtC ℓ m hd.le (u l)) y = matJ b J i l * H.val (dtC ℓ m hd.le (u l)) y :=
        ae_all_iff.2 fun l => val_smul_ae _ _
      filter_upwards [val_mulT hk N.Jx p (fun l => dtC ℓ m hd.le (u l)) i, val_finsum_ae fun l => matJ b J i l • dtC ℓ m hd.le (u l), a1]
        with y h1 h2 h3
      refine h1.trans (h2.trans ?_).symm
      exact Finset.sum_congr rfl fun l _ => by rw [h3, eJ]
    · refine H_ext ?_
      have a1 : ∀ᵐ y ∂cyl, ∀ l, H.val (mulF (ℓ + m) hd.le (matS b S i l) (isCoef_matS hs i l) (inC ℓ m hd.le (u l))) y =
          matS b S i l y * H.val (inC ℓ m hd.le (u l)) y := ae_all_iff.2 fun l => val_mulF (isCoef_matS hs i l) _
      filter_upwards [val_mulT hk N.Sx p (fun l => inC ℓ m hd.le (u l)) i,
        val_finsum_ae fun l => mulF (ℓ + m) hd.le (matS b S i l) (isCoef_matS hs i l) (inC ℓ m hd.le (u l)), a1] with y h1 h2 h3
      refine h1.trans (h2.trans ?_).symm
      exact Finset.sum_congr rfl fun l _ => by rw [h3, eS]; rfl
  · rw [neg_eq_iff_eq_neg]
    refine H_ext ?_
    have a1 : ∀ᵐ y ∂cyl, ∀ j, H.val ((2 * c j) • bump hβ 0 (ℓ + m) hd.le) y = (2 * c j) * H.val (bump hβ 0 (ℓ + m) hd.le) y :=
      ae_all_iff.2 fun l => val_smul_ae _ _
    filter_upwards [val_mulT hk N.Xx p (fun j => (2 * c j) • bump hβ 0 (ℓ + m) hd.le) i, a1,
      Neck.val_toH (m := ℓ + m) (hδ := hd.le) (isTest_deriv hβ 0), val_neg_ae (kerL b J (ℓ + m) hd.le hs hβ (-K.equivFun.symm c - K.equivFun.symm c) i),
      val_kerL (m := ℓ + m) (hδ := hd.le) (b := b) hs hβ (-K.equivFun.symm c - K.equivFun.symm c) i] with y h1 h2 h3 h4 h5
    refine h1.trans (h4.trans ?_).symm
    rw [show H.val (kerL b J (ℓ + m) hd.le hs hβ (-K.equivFun.symm c - K.equivFun.symm c) i) y = _ from h5]
    have h6 : ((-K.equivFun.symm c - K.equivFun.symm c : kerLoops J S) : C(S¹, V)) (y.2 : S¹) = -∑ j, (2 * c j) • (K j : C(S¹, V)) (y.2 : S¹) := by
      rw [Basis.equivFun_symm_apply]
      simp only [Submodule.coe_sub, Submodule.coe_neg, Submodule.coe_sum, Submodule.coe_smul, ContinuousMap.sub_apply, ContinuousMap.neg_apply,
        ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, two_mul, add_smul, Finset.sum_add_distrib]
      abel
    simp only [cutK, h2, show H.val (bump hβ 0 (ℓ + m) hd.le) y = _ from h3, sub_zero, eX]
    rw [h6, inner_neg_right, inner_sum, mul_neg, neg_neg, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [real_inner_smul_right]; ring

end Loop

/-! ## An example -/

/-- A constant loop of matrices. -/
def constMat (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] {κ ι : Type} (M : κ → ι → ℝ) : LoopMat P κ ι where
  B j i _ := M j i
  smooth _ _ := contDiff_const
  periodic _ _ _ _ := rfl

/-- `J = i`, `S = 0` on `ℂ`, with the constants `X = 1`, `Y = 1` and the gluing parameter `a(p) = p`, `|p| < 1/4`. -/
def exData : NeckData ℂ (Fin 2) (Fin 2) where
  a := id
  D := Metric.ball 0 (1 / 4)
  isOpen_D := Metric.isOpen_ball
  smooth_a := contDiffOn_id
  C := univ
  small _ hp := mem_ball_zero_iff.1 hp
  Jx := constMat ℂ (matJ Complex.orthonormalBasisOneI iStr)
  Jy := constMat ℂ (matJ Complex.orthonormalBasisOneI iStr)
  Sx := constMat ℂ 0
  Sy := constMat ℂ 0
  Xx := constMat ℂ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  Xy := constMat ℂ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  Yx := constMat ℂ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  Yy := constMat ℂ (1 : Matrix (Fin 2) (Fin 2) ℝ)
  match_J _ _ _ _ _ _ := rfl
  match_S _ _ _ _ _ _ := rfl
  match_X _ _ _ _ _ _ := rfl
  match_Y _ _ _ _ _ _ := rfl
  dual _ _ _ i j := by
    have h : ∑ l, (1 : Matrix (Fin 2) (Fin 2) ℝ) i l * (1 : Matrix (Fin 2) (Fin 2) ℝ) l j = if i = j then 1 else 0 := by
      rw [← Matrix.mul_apply, one_mul, Matrix.one_apply]
    simp only [constMat, h]
    simp

/-- `ker(-i ∂_t)` is the space of the constant loops. -/
def constLoops : ℂ ≃ₗ[ℝ] kerLoops iStr (constS 0) :=
  LinearEquiv.ofBijective
    { toFun := fun z => ⟨ContinuousMap.const _ z, mem_kerLoops_zero.2 ⟨z, fun _ => rfl⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    ⟨fun z w h => congrArg (fun k : kerLoops iStr (constS 0) => (k : C(S¹, ℂ)) 0) h, fun k => by
      obtain ⟨z, hz⟩ := mem_kerLoops_zero.1 k.2
      exact ⟨z, Subtype.ext (ContinuousMap.ext fun x => (hz x).symm)⟩⟩

/-- **(F) holds in the example**, for a sequence of weights. -/
theorem exists_exData_isoAt : ∃ (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ), ∀ (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (β : ℝ → ℝ) (hβ : IsCutoff β) (p : ℂ),
    exData.IsoAt hℓ δ h0.le hmono hβ p := by
  obtain ⟨d, hd, h⟩ := exists_admissible iStr (isSymm_constS 0)
  have hmono : StrictMono fun n : ℕ => d * (1 - 1 / ((n : ℝ) + 2)) := fun m n hmn => by
    have h1 : (m : ℝ) < n := by exact_mod_cast hmn
    have h2 : 1 / ((n : ℝ) + 2) < 1 / ((m : ℝ) + 2) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact mul_lt_mul_of_pos_left (by linarith) hd
  have h0 : 0 < d * (1 - 1 / (((0 : ℕ) : ℝ) + 2)) := by norm_num; exact hd
  refine ⟨_, h0, hmono, fun ℓ hℓ β hβ p => ?_⟩
  refine isoAt_of_loop Complex.orthonormalBasisOneI exData hℓ h0 hmono hβ (isSymm_constS 0) (isLoopSmooth_constS 0) (fun m μ hμ hle => h μ hμ (hle.trans ?_))
    (Complex.orthonormalBasisOneI.toBasis.map constLoops) (fun _ _ _ => rfl) (fun i j t => ?_) (fun i j t => ?_)
  · have : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
    nlinarith
  · rw [constS_apply, zero_smul, inner_zero_right]; rfl
  · have e : ((Complex.orthonormalBasisOneI.toBasis.map constLoops j : kerLoops iStr (constS 0)) : C(S¹, ℂ)) (t : S¹) =
        Complex.orthonormalBasisOneI j := by
      rw [Basis.map_apply, OrthonormalBasis.coe_toBasis]; rfl
    rw [e, orthonormal_iff_ite.1 Complex.orthonormalBasisOneI.orthonormal]
    exact Matrix.one_apply

/-- The filler at a periodic orbit has an example. -/
theorem exists_spliceFiller : ∃ (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ),
    Nonempty (SpliceFiller ℂ (pairSc 3 δ h0.le hmono (Fin 2)) (pairSc 2 δ h0.le hmono (Fin 2))) := by
  obtain ⟨δ, h0, hmono, h⟩ := exists_exData_isoAt
  exact ⟨δ, h0, hmono, ⟨exData.spliceFiller le_rfl δ h0 hmono isCutoff_stdCutoff fun p _ _ => h 2 le_rfl _ _ p⟩⟩

end SFT.Filler
