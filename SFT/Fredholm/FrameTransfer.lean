import SFT.Filler.Filler
import SFT.Fredholm.AsymptoticConstants
import SFT.Fredholm.NegativeWeight

/-!
# The operator `∂_s + J ∂_t + S` in a moving frame

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*,
Proposition 4.15, for a node.

Let `V` be a finite-dimensional inner product space with the complex structure `J₀`, `S₀ : S¹ → L(V)` a smooth loop of symmetric maps, and
`G(t) : V → ℝ^ι` a smooth loop of injective maps, a *frame*, with a smooth loop `L(t)` of left inverses.  Suppose that the loops of matrices
`J(t)`, `S(t)` on `ℝ^ι` satisfy

`J G = G J₀`, `J G' + S G = G S₀`.                          (*)

Then `(∂_s + J ∂_t + S)(G w) = G (∂_s w + J₀ ∂_t w + S₀ w)`.

* `Frame V ι`: the loops `G`, `L`; **`exists_frame`**: a smooth loop of injective maps has a smooth loop of left inverses.
* `frozenOp`: the operator `T_0(u, c) = ∂_s u + J ∂_t u + S u - 2β'(s) ∑ c_j X_j` of `SFT.Filler.NeckData.cylOp` (`cylOp_eq_frozenOp`), and its values
  (`vl_frozenOp`).

The operator in the frame is in `SFT.Fredholm.FrozenIso`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology MeasureTheory Function
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.Neck GWMemoir.NeckNeg SFT.Orbit SFT.Filler

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

/-! ## 1. Vectors of functions -/

section Vec

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- The action of the matrix `A(p, t)` on `ℝ^ι`. -/
def _root_.SFT.Filler.LoopMat.app (A : LoopMat P κ ι) (p : P) (t : ℝ) (x : ι → ℝ) : κ → ℝ := fun j => ∑ i, A.B j i (p, t) * x i

theorem app_add (A : LoopMat P κ ι) (p : P) (t : ℝ) (x y : ι → ℝ) : A.app p t (x + y) = A.app p t x + A.app p t y := by
  funext j; simp only [LoopMat.app, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The values of `u ∈ H^{k,d}(ℝ × S¹, ℝ^ι)`. -/
def vl (u : ι → H k hd) (y : ℝ × ℝ) : ι → ℝ := fun i => valCLM k hd (u i) y

theorem vl_mulT (hk : 2 ≤ k) (A : LoopMat P κ ι) (p : P) (u : ι → H k hd) :
    ∀ᵐ y ∂cyl, vl (mulT hk A p u) y = A.app p y.2 (vl u y) := by
  filter_upwards [ae_all_iff.2 fun j => val_mulT hk A p u j] with y e using funext e

theorem vl_ext {u v : ι → H k hd} (h : ∀ᵐ y ∂cyl, vl u y = vl v y) : u = v :=
  funext fun i => H.ext_ae (h.mono fun _ e => congrFun e i)

theorem vl_add (u v : ι → H k hd) : ∀ᵐ y ∂cyl, vl (u + v) y = vl u y + vl v y := by
  filter_upwards [ae_all_iff.2 fun i => val_add_ae (u i) (v i)] with y e using funext e

theorem vl_smul (c : ℝ) (u : ι → H k hd) : ∀ᵐ y ∂cyl, vl (c • u) y = c • vl u y := by
  filter_upwards [ae_all_iff.2 fun i => val_smul_ae c (u i)] with y e using funext e

theorem isCoef_loop (A : LoopMat P κ ι) (p : P) (j : κ) (i : ι) : IsCoef fun x : ℝ × ℝ => A.B j i (p, x.2) :=
  isCoef_of_t (f := fun t => A.B j i (p, t)) ((A.smooth j i).comp (contDiff_const.prodMk contDiff_id)) fun t => A.periodic j i p t

/-- `mulT` as a sum of multiplications by functions. -/
theorem mulT_eq_sum (hk : 2 ≤ k) (A : LoopMat P κ ι) (p : P) (u : ι → H k hd) (j : κ) :
    mulT hk A p u j = ∑ i, mulF k hd _ (isCoef_loop A p j i) (u i) := by
  refine H.ext_ae ?_
  rw [map_sum]
  filter_upwards [val_mulT hk A p u j, coeFn_sumLp Finset.univ fun i => valCLM k hd (mulF k hd _ (isCoef_loop A p j i) (u i)),
    ae_all_iff.2 fun i => val_mulF (isCoef_loop A p j i) (u i)] with y e1 e2 e3
  refine Eq.trans e1 (Eq.trans ?_ e2.symm)
  exact Finset.sum_congr rfl fun i _ => (e3 i).symm

/-- The multiplication as a continuous linear map. -/
def mulTL (_hk : 2 ≤ k) (hd : 0 ≤ d) (A : LoopMat P κ ι) (p : P) : (ι → H k hd) →L[ℝ] (κ → H k hd) :=
  ContinuousLinearMap.pi fun j => ∑ i, (mulF k hd _ (isCoef_loop A p j i)).comp (ContinuousLinearMap.proj i)

theorem mulTL_apply (hk : 2 ≤ k) (A : LoopMat P κ ι) (p : P) (u : ι → H k hd) : mulTL hk hd A p u = mulT hk A p u := by
  funext j; rw [mulT_eq_sum]; simp [mulTL]

theorem mulT_mulT (hk : 2 ≤ k) {A : LoopMat P κ ι} {B : LoopMat P ι ν} {C : LoopMat P κ ν} {p : P}
    (h : ∀ t x, A.app p t (B.app p t x) = C.app p t x) (u : ν → H k hd) : mulT hk A p (mulT hk B p u) = mulT hk C p u := by
  refine vl_ext ?_
  filter_upwards [vl_mulT hk A p (mulT hk B p u), vl_mulT hk B p u, vl_mulT hk C p u] with y e1 e2 e3
  rw [e1, e2, e3, h]

theorem mulT_id (hk : 2 ≤ k) {A : LoopMat P κ ι} {B : LoopMat P ι κ} {p : P} (h : ∀ t x, A.app p t (B.app p t x) = x)
    (u : κ → H k hd) : mulT hk A p (mulT hk B p u) = u := by
  refine vl_ext ?_
  filter_upwards [vl_mulT hk A p (mulT hk B p u), vl_mulT hk B p u] with y e1 e2
  rw [e1, e2, h]

end Vec

/-! ## 2. Frames -/

section Frames

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ι κ : Type} [Fintype ι] [Fintype κ]
  {n : ℕ}

variable (V ι) in
/-- **A frame**: a smooth loop of injective maps `G(t) : V → ℝ^ι` and a smooth loop of left inverses. -/
structure Frame where
  /-- the frame -/
  G : ℝ → V →L[ℝ] (ι → ℝ)
  /-- the left inverses -/
  L : ℝ → (ι → ℝ) →L[ℝ] V
  smooth_G : ContDiff ℝ ∞ G
  smooth_L : ContDiff ℝ ∞ L
  per_G : ∀ t, G (t + 1) = G t
  per_L : ∀ t, L (t + 1) = L t
  left : ∀ t v, L t (G t v) = v

/-- **Left inverses exist.** -/
theorem exists_frame {G : ℝ → V →L[ℝ] (ι → ℝ)} (hG : ContDiff ℝ ∞ G) (hp : ∀ t, G (t + 1) = G t) (hi : ∀ t, Injective (G t)) :
    ∃ F : Frame V ι, F.G = G := by
  let b := stdOrthonormalBasis ℝ V
  let r : ι → ℝ → V := fun i t => ∑ j, G t (b j) i • b j
  have hr : ∀ i, ContDiff ℝ ∞ (r i) := fun i => ContDiff.sum fun j _ =>
    ((contDiff_apply ℝ ℝ i).comp (hG.clm_apply contDiff_const)).smul contDiff_const
  have hr1 : ∀ i t v, ⟪r i t, v⟫ = G t v i := fun i t v => by
    simp only [r, sum_inner, real_inner_smul_left]
    conv_rhs => rw [← b.sum_repr v, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm, b.repr_apply_apply]
  let C : ℝ → V →L[ℝ] V := fun t => ∑ i, (innerSL ℝ (r i t)).smulRight (r i t)
  have hC1 : ∀ t v, C t v = ∑ i, G t v i • r i t := fun t v => by
    simp only [C, sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hr1]
  have hC : ContDiff ℝ ∞ C := ContDiff.sum fun i _ => ((innerSL ℝ).contDiff.comp (hr i)).smulRight (hr i)
  have hinj : ∀ t, Injective (C t) := fun t => (injective_iff_map_eq_zero _).2 fun v hv => by
    have h1 : ⟪C t v, v⟫ = ∑ i, G t v i * G t v i := by
      rw [hC1, sum_inner]; exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, hr1]
    rw [hv, inner_zero_left] at h1
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (G t v i)).1 h1.symm
    exact hi t (by rw [map_zero]; exact funext fun i => mul_self_eq_zero.1 (h2 i (Finset.mem_univ i)))
  let Ce : ∀ t, V ≃L[ℝ] V := fun t => (LinearEquiv.ofInjectiveEndo (C t : V →ₗ[ℝ] V) (hinj t)).toContinuousLinearEquiv
  have hCe : ∀ t, (Ce t : V →L[ℝ] V) = C t := fun t => ContinuousLinearMap.ext fun v => rfl
  have hinv : ContDiff ℝ ∞ fun t => (C t).inverse := contDiff_iff_contDiffAt.2 fun t => by
    have h1 := contDiffAt_map_inverse (𝕜 := ℝ) (n := ∞) (Ce t)
    rw [hCe] at h1
    exact h1.comp t hC.contDiffAt
  have hinv1 : ∀ t v, (C t).inverse (C t v) = v := fun t v => by
    rw [← hCe t, ContinuousLinearMap.inverse_equiv]; exact (Ce t).symm_apply_apply v
  have hCp : ∀ t, C (t + 1) = C t := fun t => by simp only [C, r, hp]
  refine ⟨⟨G, fun t => ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).smulRight ((C t).inverse (r i t)), hG,
    ContDiff.sum fun i _ => contDiff_const.smulRight (hinv.clm_apply (hr i)), hp, fun t => ?_, fun t v => ?_⟩, rfl⟩
  · simp only [hCp, r, hp]
  · have h1 := hinv1 t v
    rw [hC1, map_sum] at h1
    refine Eq.trans ?_ h1
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, map_smul]

variable {b : OrthonormalBasis (Fin n) ℝ V} (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- The matrix of a smooth loop of maps `V → ℝ^ι`. -/
def matOut (b : OrthonormalBasis (Fin n) ℝ V) {G : ℝ → V →L[ℝ] (ι → ℝ)} (hG : ContDiff ℝ ∞ G) (hp : ∀ t, G (t + 1) = G t) :
    LoopMat P ι (Fin n) where
  B i k x := G x.2 (b k) i
  smooth i k := (contDiff_apply ℝ ℝ i).comp ((hG.comp contDiff_snd).clm_apply contDiff_const)
  periodic i k p t := by simp only [hp]

variable [DecidableEq ι]

/-- The matrix of a smooth loop of maps `ℝ^ι → V`. -/
def matIn (b : OrthonormalBasis (Fin n) ℝ V) {L : ℝ → (ι → ℝ) →L[ℝ] V} (hL : ContDiff ℝ ∞ L) (hp : ∀ t, L (t + 1) = L t) :
    LoopMat P (Fin n) ι where
  B k i x := ⟪b k, L x.2 (Pi.single i 1)⟫
  smooth k i := contDiff_const.inner ℝ ((hL.comp contDiff_snd).clm_apply contDiff_const)
  periodic k i p t := by simp only [hp]

variable {P}

theorem app_matOut {G : ℝ → V →L[ℝ] (ι → ℝ)} (hG : ContDiff ℝ ∞ G) (hp : ∀ t, G (t + 1) = G t) (p : P) (t : ℝ) (x : Fin n → ℝ) :
    (matOut P b hG hp).app p t x = G t (vec b x) := by
  funext i
  rw [vec, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl

theorem app_matIn {L : ℝ → (ι → ℝ) →L[ℝ] V} (hL : ContDiff ℝ ∞ L) (hp : ∀ t, L (t + 1) = L t) (p : P) (t : ℝ) (x : ι → ℝ) :
    (matIn P b hL hp).app p t x = fun k => ⟪b k, L t x⟫ := by
  funext k
  have h : x = ∑ j, x j • (Pi.single j (1 : ℝ) : ι → ℝ) := by funext l; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h, map_sum, inner_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, real_inner_smul_right, mul_comm]; rfl

/-- The matrix of a smooth loop of endomorphisms of `V`. -/
def matEnd (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (b : OrthonormalBasis (Fin n) ℝ V)
    {A : ℝ → V →L[ℝ] V} (hA : ContDiff ℝ ∞ A) (hp : ∀ t, A (t + 1) = A t) : LoopMat P (Fin n) (Fin n) where
  B k l x := ⟪b k, A x.2 (b l)⟫
  smooth k l := contDiff_const.inner ℝ ((hA.comp contDiff_snd).clm_apply contDiff_const)
  periodic k l p t := by simp only [hp]

theorem app_matEnd {A : ℝ → V →L[ℝ] V} (hA : ContDiff ℝ ∞ A) (hp : ∀ t, A (t + 1) = A t) (p : P) (t : ℝ) (x : Fin n → ℝ) :
    (matEnd P b hA hp).app p t x = fun k => ⟪b k, A t (vec b x)⟫ := by
  funext k
  rw [inner_clm_vec]; rfl

theorem vec_add (x y : Fin n → ℝ) : vec b (x + y) = vec b x + vec b y := by
  simp only [vec, Pi.add_apply, add_smul, Finset.sum_add_distrib]

end Frames

/-! ## 3. The operator -/

section Op

variable {ν : Type} [Fintype ν] {ℓ m : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- The identity `H^{ℓ+1+m,d} → H^{ℓ+m+1,d}`. -/
def up (u : ν → H (ℓ + 1 + m) hd) : ν → H (ℓ + m + 1) hd := fun i => inclH hd hd (by omega : ℓ + m + 1 ≤ ℓ + 1 + m) le_rfl (u i)

theorem vl_up (u : ν → H (ℓ + 1 + m) hd) : vl (up u) = vl u := rfl

theorem vl_inC (u : ν → H (ℓ + 1 + m) hd) : vl (fun i => inC ℓ m hd (u i)) = vl u := rfl

theorem up_surjective : Surjective (up : (ν → H (ℓ + 1 + m) hd) → ν → H (ℓ + m + 1) hd) := fun v =>
  ⟨fun i => inclH hd hd (by omega : ℓ + 1 + m ≤ ℓ + m + 1) le_rfl (v i), vl_ext (ae_of_all _ fun _ => rfl)⟩

theorem norm_le_up (u : ν → H (ℓ + 1 + m) hd) : ‖u‖ ≤ ‖up u‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  have h1 : u i = inclH hd hd (by omega : ℓ + 1 + m ≤ ℓ + m + 1) le_rfl (up u i) := H.ext_ae (ae_of_all _ fun _ => rfl)
  rw [h1]
  exact (norm_inclL_le hd hd (by omega : ℓ + 1 + m ≤ ℓ + m + 1) le_rfl _).trans (norm_le_pi_norm (up u) i)

theorem up_injective : Injective (up : (ν → H (ℓ + 1 + m) hd) → ν → H (ℓ + m + 1) hd) := fun u v h =>
  vl_ext (ae_of_all _ fun y => by rw [← vl_up u, ← vl_up v, h])

variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

theorem up_mulT (hℓ : 2 ≤ ℓ) (A : LoopMat P κ ι) (p : P) (u : ι → H (ℓ + 1 + m) hd) :
    up (mulT (by omega) A p u) = mulT (by omega) A p (up u) := by
  refine vl_ext ?_
  filter_upwards [vl_mulT (by omega) A p u, vl_mulT (by omega) A p (up u)] with y e1 e2
  rw [vl_up, e1, e2, vl_up]

theorem inC_mulT (hℓ : 2 ≤ ℓ) (A : LoopMat P κ ι) (p : P) (u : ι → H (ℓ + 1 + m) hd) :
    (fun j => inC ℓ m hd (mulT (by omega) A p u j)) = mulT (by omega) A p fun i => inC ℓ m hd (u i) := by
  refine vl_ext ?_
  filter_upwards [vl_mulT (by omega) A p u, vl_mulT (by omega) A p fun i => inC ℓ m hd (u i)] with y e1 e2
  rw [vl_inC, e1, e2, vl_inC]

theorem mulF_congr {k : ℕ} {A B : ℝ × ℝ → ℝ} (h : A = B) (hA : IsCoef A) (hB : IsCoef B) (u : H k hd) :
    mulF k hd A hA u = mulF k hd B hB u := by subst h; rfl

theorem mulF_const {k : ℕ} (c : ℝ) (u : H k hd) : mulF k hd _ (IsCoef.const c) u = c • u := by
  refine H.ext_ae ?_
  filter_upwards [val_mulF (IsCoef.const c) u, val_smul_ae c u] with y e1 e2
  exact e1.trans e2.symm

theorem Ds_snd (f : ℝ → ℝ) (hf : Differentiable ℝ f) : Ds (fun x : ℝ × ℝ => f x.2) = fun _ => 0 := by
  funext x
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => f x.2) _ x := (hf x.2).hasDerivAt.hasFDerivAt.comp x hasFDerivAt_snd
  rw [Ds, h1.fderiv]; simp

theorem Dt_snd (f f' : ℝ → ℝ) (hf : ∀ t, HasDerivAt f (f' t) t) : Dt (fun x : ℝ × ℝ => f x.2) = fun x => f' x.2 := by
  funext x
  have h1 : HasFDerivAt (fun x : ℝ × ℝ => f x.2) _ x := (hf x.2).hasFDerivAt.comp x hasFDerivAt_snd
  rw [Dt, h1.fderiv]; simp

/-- `∂_s (A w) = A ∂_s w`. -/
theorem dsC_mulT (hℓ : 2 ≤ ℓ) (A : LoopMat P κ ι) (p : P) (u : ι → H (ℓ + 1 + m) hd) :
    (fun j => dsC ℓ m hd (mulT (by omega) A p u j)) = mulT (by omega) A p fun i => dsC ℓ m hd (u i) := by
  funext j
  change dsH (ℓ + m) hd (up (mulT (by omega) A p u) j) = _
  rw [up_mulT hℓ, mulT_eq_sum, mulT_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : Differentiable ℝ fun t => A.B j i (p, t) :=
    ((A.smooth j i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  rw [dsH_mulF, mulF_congr (Ds_snd _ hc) _ (IsCoef.const 0), mulF_const, zero_smul, add_zero]
  rfl

/-- `∂_t (A w) = A ∂_t w + A' w`. -/
theorem dtC_mulT (hℓ : 2 ≤ ℓ) (A A' : LoopMat P κ ι) (p : P) (h : ∀ j i t, HasDerivAt (fun t => A.B j i (p, t)) (A'.B j i (p, t)) t)
    (u : ι → H (ℓ + 1 + m) hd) : (fun j => dtC ℓ m hd (mulT (by omega) A p u j)) =
      mulT (by omega) A p (fun i => dtC ℓ m hd (u i)) + mulT (by omega) A' p fun i => inC ℓ m hd (u i) := by
  funext j
  change dtH (ℓ + m) hd (up (mulT (by omega) A p u) j) = _
  rw [up_mulT hℓ, mulT_eq_sum, Pi.add_apply, mulT_eq_sum, mulT_eq_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dtH_mulF, mulF_congr (Dt_snd _ _ (h j i)) _ (isCoef_loop A' p j i)]
  rfl

variable {β : ℝ → ℝ}

/-- **`T_0(u, c) = ∂_s u + J ∂_t u + S u - 2β'(s) ∑ c_j X_j`**; this is `SFT.Filler.NeckData.cylOp` at `e = 0`. -/
def frozenOp (hℓ : 2 ≤ ℓ) (m : ℕ) (hd : 0 ≤ d) (hβ : IsCutoff β) (J S : LoopMat P ι ι) (X : LoopMat P ι κ) (p : P)
    (y : (ι → H (ℓ + 1 + m) hd) × (κ → ℝ)) : ι → H (ℓ + m) hd := fun i =>
  DT hℓ m J S p y.1 i - mulT (by omega) X p (fun j => (2 * y.2 j) • bump hβ 0 (ℓ + m) hd) i

theorem cylOp_eq_frozenOp [DecidableEq κ] (N : NeckData P ι κ) (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    (hβ : IsCutoff β) (p : P) (m : ℕ) : N.cylOp hℓ δ h0 hmono hβ 0 p m =
      frozenOp hℓ m (δ_nonneg δ h0 hmono m) hβ N.Jx N.Sx N.Xx p := rfl

theorem vl_frozenOp (hℓ : 2 ≤ ℓ) (hβ : IsCutoff β) (J S : LoopMat P ι ι) (X : LoopMat P ι κ) (p : P)
    (y : (ι → H (ℓ + 1 + m) hd) × (κ → ℝ)) : ∀ᵐ x ∂cyl, vl (frozenOp hℓ m hd hβ J S X p y) x =
      vl (fun i => dsC ℓ m hd (y.1 i)) x + (J.app p x.2 (vl (fun i => dtC ℓ m hd (y.1 i)) x) + S.app p x.2 (vl y.1 x)) -
        X.app p x.2 ((2 * deriv β x.1) • y.2) := by
  have hk : 2 ≤ ℓ + m := by omega
  let a : ι → H (ℓ + m) hd := fun i => dsC ℓ m hd (y.1 i)
  let b₁ := mulT hk J p fun i => dtC ℓ m hd (y.1 i)
  let b₂ := mulT hk S p fun i => inC ℓ m hd (y.1 i)
  let b₃ := mulT hk X p fun j => (2 * y.2 j) • bump hβ 0 (ℓ + m) hd
  have e0 : frozenOp hℓ m hd hβ J S X p y = a + (b₁ + b₂) + (-1 : ℝ) • b₃ := by
    funext i; rw [neg_one_smul]; exact sub_eq_add_neg _ _
  rw [e0]
  filter_upwards [vl_add (a + (b₁ + b₂)) ((-1 : ℝ) • b₃), vl_add a (b₁ + b₂), vl_add b₁ b₂, vl_smul (-1) b₃,
    vl_mulT hk J p fun i => dtC ℓ m hd (y.1 i), vl_mulT hk S p fun i => inC ℓ m hd (y.1 i),
    vl_mulT hk X p fun j => (2 * y.2 j) • bump hβ 0 (ℓ + m) hd,
    ae_all_iff.2 fun j => val_smul_ae (2 * y.2 j) (bump hβ 0 (ℓ + m) hd),
    Neck.val_toH (m := ℓ + m) (hδ := hd) (isTest_deriv hβ 0)] with x e1 e2 e3 e4 e5 e6 e7 e8 e9
  have e10 : vl (fun j => (2 * y.2 j) • bump hβ 0 (ℓ + m) hd) x = (2 * deriv β x.1) • y.2 := by
    funext j
    refine (e8 j).trans ?_
    rw [show H.val (bump hβ 0 (ℓ + m) hd) x = _ from e9]
    simp only [sub_zero, Pi.smul_apply, smul_eq_mul]; ring
  rw [e1, e2, e3, e4, e5, e6, e7, e10, neg_one_smul, ← sub_eq_add_neg]
  rfl

end Op

end SFT.Fredholm
