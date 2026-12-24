import SFT.Orbit.CylinderDerivative

/-!
# The Cauchy–Riemann operator near a periodic orbit, on a half-cylinder

Fish–Hofer, Notes II, 3.8 (the map in Lemma 3.3 of 3.8, used in the proof of its Proposition 3.1); blueprint 14.4, 15.3, 15.4 (2).

Let `J : P × ℝ^ι → End(ℝ × ℝ^ι)` be smooth, `P` a finite-dimensional space of parameters, and `q̄ : P × ℝ → ℝ^ι` a smooth
family of loops, `1`-periodic in `t` (`CRData`).  For `k` in `H^{3,δ}(I × S¹, ℝ × ℝ^ι)`, `I ⊆ ℝ` open, write `k̄` for its
`ℝ^ι`-component, and

  `𝒟₀(p, k) = ½ [∂_s k + J(p, q̄ + k̄) ∂_t k + (J(p, q̄ + k̄) - J(p, q̄)) (0, ∂_t q̄)]`.

* **`CRData.contDiff_crLvl`**: `𝒟₀` is `C^∞`, jointly in `(p, k)`, from `P × H^{3+m,δ_m}(I × S¹)` to `H^{2+m,δ_m}(I × S¹)`, for
  every `m`; **`CRData.isScSmooth_crSc`**: it is sc-smooth; `CRData.vfn_crLvl`, `CRData.vfn_crSc`: its values.
* **`CRData.crLvl_eq_dbar`**: let `q(s, t) = (Ts + c, q̄(p, t))` satisfy `∂_s q + J(p, q̄) ∂_t q = 0`, i.e.
  `(T, 0) + J(p, q̄(p, t)) (0, ∂_t q̄(p, t)) = 0` (`CRData.IsHol`).  Then `𝒟₀(p, k)` is the Cauchy–Riemann expression
  `½ (∂_s w + J(p, w̄) ∂_t w)` of `w = q + k`: for every continuous representative `G` of `k` the function `w = q + G` is
  differentiable almost everywhere on `I × S¹`, and the values of `𝒟₀(p, k)` are given by its partial derivatives.
* **`CRData.vfn_fderiv_crLvl`**: the linearization of `𝒟₀` at `(p, k)`; `CRData.vfn_fderiv_crLvl_of_isHol`: along
  solutions `q`.

The case of a periodic orbit is in `SFT.Orbit.CauchyRiemannOrbit`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg

noncomputable section

namespace SFT.Orbit

/-! ## 1. Coordinates on `ℝ × ℝ^ι` -/

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ι : Type} [Fintype ι]

/-- The target `ℝ × ℝ^ι`. -/
abbrev Tgt (ι : Type) : Type := ℝ × (ι → ℝ)

/-- The coordinates of `ℝ × ℝ^ι`: the index `none` is the factor `ℝ`. -/
def vecE (ι : Type) [Fintype ι] : (Option ι → ℝ) ≃L[ℝ] Tgt ι :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x none, fun i => x (some i))
      invFun := fun v o => o.elim v.1 v.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by funext o; cases o <;> rfl
      right_inv := fun _ => rfl }

lemma vecE_apply (x : Option ι → ℝ) : vecE ι x = (x none, fun i => x (some i)) := rfl

/-- The matrix of an endomorphism of `ℝ × ℝ^ι`. -/
def entry [DecidableEq ι] (A : Tgt ι →L[ℝ] Tgt ι) (i j : Option ι) : ℝ :=
  (vecE ι).symm (A (vecE ι (Pi.single j 1))) i

lemma entry_sum [DecidableEq ι] (A : Tgt ι →L[ℝ] Tgt ι) (x : Option ι → ℝ) (i : Option ι) :
    (vecE ι).symm (A (vecE ι x)) i = ∑ j, entry A i j * x j := by
  have h : x = ∑ j, x j • (Pi.single j (1 : ℝ) : Option ι → ℝ) := by
    funext l; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [h]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-! ## 2. The data -/

/-- A smooth family `J(p, ·)` of fields of endomorphisms of `ℝ × ℝ^ι`, invariant under translations in `ℝ`, and a smooth
family of loops `q̄(p, ·)` in `ℝ^ι`. -/
structure CRData (P ι : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι] where
  /-- the endomorphisms -/
  J : P × (ι → ℝ) → Tgt ι →L[ℝ] Tgt ι
  /-- the loops -/
  q : P × ℝ → ι → ℝ
  smooth_J : ContDiff ℝ ∞ J
  smooth_q : ContDiff ℝ ∞ q
  periodic : ∀ p t, q (p, t + 1) = q (p, t)

namespace CRData

variable (D : CRData P ι)

/-- The derivative `∂_t q̄`. -/
def qt (x : P × ℝ) : ι → ℝ := fderiv ℝ D.q x (0, 1)

lemma smooth_qt : ContDiff ℝ ∞ D.qt :=
  (D.smooth_q.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

lemma hasDerivAt_q (p : P) (t : ℝ) : HasDerivAt (fun t => D.q (p, t)) (D.qt (p, t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => (p, t)) ((0 : P), (1 : ℝ)) t :=
    (hasDerivAt_const t p).prodMk (hasDerivAt_id t)
  exact ((D.smooth_q.differentiable (by simp)) (p, t)).hasFDerivAt.comp_hasDerivAt t h1

lemma periodic_qt (p : P) (t : ℝ) : D.qt (p, t + 1) = D.qt (p, t) := by
  have h1 := (D.hasDerivAt_q p (t + 1)).comp_add_const t 1
  simp only [D.periodic] at h1
  exact h1.unique (D.hasDerivAt_q p t)

/-- **The cylinder `q(s, t) = (Ts + c, q̄(p, t))` satisfies `∂_s q + J(p, q̄) ∂_t q = 0`.** -/
def IsHol (T : ℝ) (p : P) : Prop :=
  ∀ t, ((T, 0) : Tgt ι) + D.J (p, D.q (p, t)) (0, D.qt (p, t)) = 0

/-- The coefficients of `∂_t k`. -/
def coef [DecidableEq ι] (i j : Option ι) (x : P × ℝ × (ι → ℝ)) : ℝ :=
  1 / 2 * entry (D.J (x.1, D.q (x.1, x.2.1) + x.2.2)) i j

lemma smooth_J' : ContDiff ℝ ∞ fun x : P × ℝ × (ι → ℝ) => D.J (x.1, D.q (x.1, x.2.1) + x.2.2) :=
  D.smooth_J.comp (contDiff_fst.prodMk ((D.smooth_q.comp (by fun_prop)).add (by fun_prop)))

lemma smT_coef [DecidableEq ι] (i j : Option ι) : SmT (D.coef i j) where
  smooth := by
    have h1 : ContDiff ℝ ∞ fun x : P × ℝ × (ι → ℝ) =>
        (vecE ι).symm (D.J (x.1, D.q (x.1, x.2.1) + x.2.2) (vecE ι (Pi.single j 1))) :=
      (vecE ι).symm.contDiff.comp (D.smooth_J'.clm_apply contDiff_const)
    exact contDiff_const.mul (contDiff_pi.1 h1 i)
  periodic p t z := by simp only [coef, D.periodic]

/-- The term `½ (J(p, q̄ + z) - J(p, q̄)) (0, ∂_t q̄)`. -/
def zeroth (i : Option ι) (x : P × ℝ × (ι → ℝ)) : ℝ :=
  1 / 2 * (vecE ι).symm ((D.J (x.1, D.q (x.1, x.2.1) + x.2.2) - D.J (x.1, D.q (x.1, x.2.1)))
    (0, D.qt (x.1, x.2.1))) i

lemma nem_zeroth (i : Option ι) : Nem (D.zeroth i) where
  smooth := by
    have h0 : ContDiff ℝ ∞ fun x : P × ℝ × (ι → ℝ) => D.J (x.1, D.q (x.1, x.2.1)) :=
      D.smooth_J.comp (contDiff_fst.prodMk (D.smooth_q.comp (by fun_prop)))
    have h1 : ContDiff ℝ ∞ fun x : P × ℝ × (ι → ℝ) => ((0 : ℝ), D.qt (x.1, x.2.1)) :=
      contDiff_const.prodMk (D.smooth_qt.comp (by fun_prop))
    exact contDiff_const.mul
      (contDiff_pi.1 ((vecE ι).symm.contDiff.comp ((D.smooth_J'.sub h0).clm_apply h1)) i)
  periodic p t z := by simp only [zeroth, D.periodic, D.periodic_qt]
  zero p t := by simp [zeroth]

end CRData

/-! ## 3. The map `𝒟₀` -/

variable {I : Set ℝ} {E F : ScBanach} {M : SobModel I E} {N : SobModel I F}

/-- The values of a tuple in `H^{k,δ}(I × S¹, ℝ × ℝ^ι)`. -/
def SobModel.vfn (M : SobModel I E) {m : ℕ} (w : Option ι → E m) (y : ℝ × ℝ) : Tgt ι :=
  vecE ι fun o => M.fn (w o) y

lemma SobModel.vfn_snd (M : SobModel I E) {m : ℕ} (w : Option ι → E m) (y : ℝ × ℝ) :
    (M.vfn w y).2 = fun i => M.fn (w (some i)) y := rfl

namespace CRData

variable (D : CRData P ι) (h : DerivPair M N)

open Classical in
/-- **`𝒟₀(p, k) = ½ [∂_s k + J(p, q̄ + k̄) ∂_t k + (J(p, q̄ + k̄) - J(p, q̄)) (0, ∂_t q̄)]`** on level `m`. -/
def crLvl (m : ℕ) (x : P × (Option ι → E m)) : Option ι → F m := fun i =>
  (1 / 2 : ℝ) • h.ds m (x.2 i) +
    M.mulComp N (D.smT_coef i) (h.three_le m) (h.two_le m) (Nat.le_of_succ_le (h.succ_le m))
      (x.1, (fun l => x.2 (some l)), fun j => h.dt m (x.2 j)) +
    N.comp (D.nem_zeroth i) (h.two_le m) (x.1, fun l => h.incl m (x.2 (some l)))

/-- The pointwise expression of `𝒟₀`, for the values `z` of `k`, `a` of `∂_s k`, `b` of `∂_t k`. -/
def expr (p : P) (t : ℝ) (z a b : Tgt ι) : Tgt ι :=
  (1 / 2 : ℝ) • (a + D.J (p, D.q (p, t) + z.2) b +
    (D.J (p, D.q (p, t) + z.2) - D.J (p, D.q (p, t))) (0, D.qt (p, t)))

/-- **The values of `𝒟₀(p, k)`.** -/
theorem vfn_crLvl {m : ℕ} (p : P) (k : Option ι → E m) : ∀ᵐ y ∂cyl, y.1 ∈ I →
    N.vfn (D.crLvl h m (p, k)) y = D.expr p y.2 (M.vfn k y)
      (N.vfn (fun o => h.ds m (k o)) y) (N.vfn (fun o => h.dt m (k o)) y) := by
  classical
  have key : ∀ᵐ y ∂cyl, ∀ i, y.1 ∈ I → N.fn (D.crLvl h m (p, k) i) y =
      1 / 2 * N.fn (h.ds m (k i)) y + (∑ j, D.coef i j (p, y.2, fun l => M.fn (k (some l)) y) *
        N.fn (h.dt m (k j)) y) + D.zeroth i (p, y.2, fun l => M.fn (k (some l)) y) :=
    ae_all_iff.2 fun i => by
      have h0 : ∀ᵐ y ∂cyl, ∀ l, y.1 ∈ I → N.fn (h.incl m (k (some l))) y = M.fn (k (some l)) y :=
        ae_all_iff.2 fun l => h.fn_incl _
      filter_upwards [N.fn_add ((1 / 2 : ℝ) • h.ds m (k i) + M.mulComp N (D.smT_coef i) (h.three_le m)
          (h.two_le m) (Nat.le_of_succ_le (h.succ_le m))
          (p, (fun l => k (some l)), fun j => h.dt m (k j)))
          (N.comp (D.nem_zeroth i) (h.two_le m) (p, fun l => h.incl m (k (some l)))),
        N.fn_add ((1 / 2 : ℝ) • h.ds m (k i)) (M.mulComp N (D.smT_coef i) (h.three_le m)
          (h.two_le m) (Nat.le_of_succ_le (h.succ_le m))
          (p, (fun l => k (some l)), fun j => h.dt m (k j))),
        N.fn_smul (1 / 2) (h.ds m (k i)),
        M.fn_mulComp N (D.smT_coef i) (h.three_le m) (h.two_le m) (Nat.le_of_succ_le (h.succ_le m))
          (p, (fun l => k (some l)), fun j => h.dt m (k j)),
        N.fn_comp (D.nem_zeroth i) (h.two_le m) (p, fun l => h.incl m (k (some l))), h0]
        with y e1 e2 e3 e4 e5 e6 hy
      have e7 : (fun l => N.fn (h.incl m (k (some l))) y) = fun l => M.fn (k (some l)) y :=
        funext fun l => e6 l hy
      refine (e1 hy).trans ?_
      rw [e2 hy, e3 hy, e4 hy, e5 hy]
      simp only [e7]
  filter_upwards [key] with y e hy
  apply (vecE ι).symm.injective
  funext i
  rw [SobModel.vfn, ContinuousLinearEquiv.symm_apply_apply, e i hy]
  simp only [expr, map_smul, map_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul, coef, zeroth]
  rw [SobModel.vfn_snd, SobModel.vfn, SobModel.vfn, ContinuousLinearEquiv.symm_apply_apply, entry_sum, mul_add,
    mul_add, Finset.mul_sum]
  congr 2
  exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

/-- **`𝒟₀` is `C^∞` on every level**, jointly in the parameters and in `k`. -/
theorem contDiff_crLvl (m : ℕ) : ContDiff ℝ ∞ (D.crLvl h m) := by
  classical
  refine contDiff_pi.2 fun i => ?_
  have hc : ∀ o, ContDiff ℝ ∞ fun x : P × (Option ι → E m) => x.2 o := fun o =>
    (contDiff_apply ℝ (E m) o).comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun x : P × (Option ι → E m) => (1 / 2 : ℝ) • h.ds m (x.2 i) :=
    contDiff_const.smul ((h.ds m).contDiff.comp (hc i))
  have h2 : ContDiff ℝ ∞ fun x : P × (Option ι → E m) =>
      ((x.1, (fun l => x.2 (some l)), fun j => h.dt m (x.2 j)) :
        P × (ι → E m) × (Option ι → F m)) :=
    contDiff_fst.prodMk ((contDiff_pi.2 fun l => hc (some l)).prodMk
      (contDiff_pi.2 fun j => (h.dt m).contDiff.comp (hc j)))
  have h3 : ContDiff ℝ ∞ fun x : P × (Option ι → E m) =>
      ((x.1, fun l => h.incl m (x.2 (some l))) : P × (ι → F m)) :=
    contDiff_fst.prodMk (contDiff_pi.2 fun l => (h.incl m).contDiff.comp (hc (some l)))
  exact (h1.add ((M.contDiff_mulComp N (D.smT_coef i) (h.three_le m) (h.two_le m)
    (Nat.le_of_succ_le (h.succ_le m))).comp h2)).add
      ((N.contDiff_comp (D.nem_zeroth i) (h.two_le m)).comp h3)

/-- Tuples in `F_m` are determined by their values. -/
lemma _root_.SFT.Orbit.SobModel.vfn_ext (N : SobModel I F) {m : ℕ} {w w' : Option ι → F m}
    (e : ∀ᵐ y ∂cyl, y.1 ∈ I → N.vfn w y = N.vfn w' y) : w = w' :=
  funext fun i => (N.ext_iff _ _).2 (e.mono fun _ hy hyI =>
    congrFun ((vecE ι).injective (hy hyI)) i)

/-- The inclusions of the levels, for tuples. -/
lemma _root_.SFT.Orbit.SobModel.vfn_toBase (N : SobModel I F) {m : ℕ} (w : Option ι → F m) :
    ∀ᵐ y ∂cyl, y.1 ∈ I → N.vfn (m := 0) (fun i => F.toBase m (w i)) y = N.vfn w y := by
  have h1 : ∀ᵐ y ∂cyl, ∀ i, y.1 ∈ I → N.fn (m := 0) (F.toBase m (w i)) y = N.fn (w i) y :=
    ae_all_iff.2 fun i => N.fn_toBase (w i)
  filter_upwards [h1] with y e hy
  exact congrArg (vecE ι) (funext fun i => e i hy)

lemma toBase_crLvl (m : ℕ) (x : ((ScBanach.const P).prod (finPiSc fun _ : Option ι => E)) m) :
    (finPiSc fun _ : Option ι => F).toBase m (D.crLvl h m x) =
      D.crLvl h 0 (((ScBanach.const P).prod (finPiSc fun _ : Option ι => E)).toBase m x) := by
  obtain ⟨p, k⟩ := x
  refine (finPiScale_toBase (fun _ : Option ι => F.toScScale) m _).trans ?_
  rw [SobModel.prod_pi_toBase]
  refine N.vfn_ext ?_
  have h1 : ∀ᵐ y ∂cyl, ∀ i, y.1 ∈ I →
      N.fn (h.ds 0 (E.toBase m (k i))) y = N.fn (h.ds m (k i)) y ∧
        N.fn (h.dt 0 (E.toBase m (k i))) y = N.fn (h.dt m (k i)) y :=
    ae_all_iff.2 fun i => h.fn_toBase_deriv (k i)
  filter_upwards [N.vfn_toBase (D.crLvl h m (p, k)), D.vfn_crLvl h p k,
    D.vfn_crLvl h (m := 0) p (fun i => E.toBase m (k i)), M.vfn_toBase k, h1] with y e1 e2 e3 e4 e5 hy
  refine (e1 hy).trans ((e2 hy).trans (Eq.trans ?_ (e3 hy).symm))
  rw [e4 hy]
  congr 1
  · exact congrArg (vecE ι) (funext fun i => ((e5 i hy).1).symm)
  · exact congrArg (vecE ι) (funext fun i => ((e5 i hy).2).symm)

/-- **`𝒟₀`** as a map `P ⊕ E^{1+N} → F^{1+N}` of sc-Banach spaces. -/
def crSc : ((ScBanach.const P).prod (finPiSc fun _ : Option ι => E)) 0 → (finPiSc fun _ : Option ι => F) 0 :=
  D.crLvl h 0

/-- **`𝒟₀` is sc-smooth.** -/
theorem isScSmooth_crSc : IsScSmooth univ (D.crSc h) :=
  (SobModel.isScSmooth_of_levels (E := (ScBanach.const P).prod (finPiSc fun _ : Option ι => E))
    (F := finPiSc fun _ : Option ι => F) _ (D.toBase_crLvl h) (D.contDiff_crLvl h)).1

/-- It is `C^∞` on every level ("ssc-smooth" in the source). -/
theorem contDiff_levelMap_crSc (m : ℕ) : ContDiff ℝ ∞ (levelMap (D.crSc h) m) :=
  (SobModel.isScSmooth_of_levels (E := (ScBanach.const P).prod (finPiSc fun _ : Option ι => E))
    (F := finPiSc fun _ : Option ι => F) _ (D.toBase_crLvl h) (D.contDiff_crLvl h)).2 m

/-- The level maps of `crSc` are the maps `crLvl`. -/
theorem levelMap_crSc (m : ℕ) : levelMap (D.crSc h) m = D.crLvl h m :=
  funext fun x => levelMap_eq_of_toBase_eq (D.toBase_crLvl h m x)

/-! ## 4. The Cauchy–Riemann expression of `q + k` -/

lemma expr_eq_of_isHol {T : ℝ} {p : P} (hq : D.IsHol T p) (t : ℝ) (z a b : Tgt ι) :
    D.expr p t z a b =
      (1 / 2 : ℝ) • ((T, 0) + a + D.J (p, D.q (p, t) + z.2) ((0, D.qt (p, t)) + b)) := by
  have h1 := hq t
  rw [expr, _root_.sub_apply, map_add, eq_neg_of_add_eq_zero_right h1]
  congr 1; abel

/-- **`𝒟₀(p, k)` is the Cauchy–Riemann expression of `w = q + k`**, `q(s, t) = (Ts + c, q̄(p, t))`, if `q` is a solution: let
`G : ℝ × ℝ → ℝ × ℝ^ι` be continuous on `I × (0,1)` and represent `k`.  Then for almost every `y ∈ I × S¹` the function `w = q + G` is
differentiable at `y` and `𝒟₀(p, k)(y) = ½ (∂_s w(y) + J(p, w̄(y)) ∂_t w(y))`. -/
theorem crLvl_eq_dbar {T : ℝ} {p : P} (hq : D.IsHol T p) (c : ℝ) {m : ℕ} (k : Option ι → E m)
    {G : ℝ × ℝ → Tgt ι} (hG : ContinuousOn G (I ×ˢ Ioo 0 1))
    (hk : ∀ᵐ y ∂cyl, y.1 ∈ I → M.vfn k y = G y) :
    let w : ℝ × ℝ → Tgt ι := fun y => (T * y.1 + c, D.q (p, y.2)) + G y
    ∀ᵐ y ∂cyl, y.1 ∈ I → DifferentiableAt ℝ w y ∧
      N.vfn (D.crLvl h m (p, k)) y =
        (1 / 2 : ℝ) • (fderiv ℝ w y (1, 0) + D.J (p, (w y).2) (fderiv ℝ w y (0, 1))) := by
  intro w
  set g : Option ι → ℝ × ℝ → ℝ := fun o y => (vecE ι).symm (G y) o
  have hg : ∀ o, ContinuousOn (g o) (I ×ˢ Ioo 0 1) := fun o =>
    (continuous_apply o).comp_continuousOn ((vecE ι).symm.continuous.comp_continuousOn hG)
  have h1 : ∀ᵐ y ∂cyl, ∀ o, y.1 ∈ I → HasFDerivAt (g o)
      (N.fn (h.ds m (k o)) y • ContinuousLinearMap.fst ℝ ℝ ℝ +
        N.fn (h.dt m (k o)) y • ContinuousLinearMap.snd ℝ ℝ ℝ) y :=
    ae_all_iff.2 fun o => h.hasFDerivAt_rep (k o) (hg o) (hk.mono fun y e hy => by
      have := congrArg (fun v => (vecE ι).symm v o) (e hy)
      simpa only [SobModel.vfn, ContinuousLinearEquiv.symm_apply_apply] using this)
  filter_upwards [h1, D.vfn_crLvl h p k, hk] with y e1 e2 e3 hy
  -- the derivative of `G`
  set a := N.vfn (fun o => h.ds m (k o)) y with ha
  set b := N.vfn (fun o => h.dt m (k o)) y with hb
  have h2 : HasFDerivAt (fun y => (vecE ι) (fun o => g o y))
      ((vecE ι : (Option ι → ℝ) →L[ℝ] Tgt ι).comp (ContinuousLinearMap.pi fun o =>
        N.fn (h.ds m (k o)) y • ContinuousLinearMap.fst ℝ ℝ ℝ +
          N.fn (h.dt m (k o)) y • ContinuousLinearMap.snd ℝ ℝ ℝ)) y :=
    (vecE ι).hasFDerivAt.comp y (hasFDerivAt_pi.2 fun o => e1 o hy)
  have h3 : (fun y => (vecE ι) (fun o => g o y)) = G := funext fun y =>
    (vecE ι).apply_symm_apply (G y)
  rw [h3] at h2
  -- the derivative of `q`
  have h4 : HasFDerivAt (fun y : ℝ × ℝ => ((T * y.1 + c, D.q (p, y.2)) : Tgt ι))
      ((T • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.toSpanSingleton ℝ (D.qt (p, y.2))).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))) y :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.const_mul T).add_const c).prodMk
      ((D.hasDerivAt_q p y.2).hasFDerivAt.comp y (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
  have h5 : HasFDerivAt w _ y := h4.add h2
  refine ⟨h5.differentiableAt, ?_⟩
  have ha' : fderiv ℝ w y (1, 0) = (T, 0) + a := by
    rw [h5.fderiv, ha, SobModel.vfn]
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
    congr 1
    · simp
    · refine congrArg (vecE ι) (funext fun o => ?_)
      simp
  have hb' : fderiv ℝ w y (0, 1) = (0, D.qt (p, y.2)) + b := by
    rw [h5.fderiv, hb, SobModel.vfn]
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
    congr 1
    · simp
    · refine congrArg (vecE ι) (funext fun o => ?_)
      simp
  have hw : (w y).2 = D.q (p, y.2) + (M.vfn k y).2 := by rw [e3 hy]; rfl
  rw [e2 hy, D.expr_eq_of_isHol hq, ha', hb', hw]

/-! ## 5. The linearization -/

/-- The derivative of the pointwise expression in the direction `(p̂, k̂)`: here `z, b` are the values of `k`, `∂_t k`, and
`ẑ, â, b̂` those of `k̂`, `∂_s k̂`, `∂_t k̂`. -/
def linExpr (p p' : P) (t : ℝ) (z b z' a' b' : Tgt ι) : Tgt ι :=
  let u : P × (ι → ℝ) := (p, D.q (p, t) + z.2)
  let u' : P × (ι → ℝ) := (p', fderiv ℝ D.q (p, t) (p', 0) + z'.2)
  (1 / 2 : ℝ) • (a' + D.J u b' + fderiv ℝ D.J u u' b +
    (D.J u - D.J (p, D.q (p, t))) (0, fderiv ℝ D.qt (p, t) (p', 0)) +
    (fderiv ℝ D.J u u' - fderiv ℝ D.J (p, D.q (p, t)) (p', fderiv ℝ D.q (p, t) (p', 0)))
      (0, D.qt (p, t)))

lemma hasDerivAt_line {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (x v : X) :
    HasDerivAt (fun ε : ℝ => x + ε • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x

/-- The chain rule along a line. -/
lemma hasDerivAt_along {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} (hf : ContDiff ℝ ∞ f) {g : ℝ → X} {x v : X} (hg : HasDerivAt g v 0) (h0 : g 0 = x) :
    HasDerivAt (fun ε => f (g ε)) (fderiv ℝ f x v) 0 := by
  have h1 : HasFDerivAt f (fderiv ℝ f x) (g 0) := by
    rw [h0]; exact (hf.differentiable (by simp) x).hasFDerivAt
  exact h1.comp_hasDerivAt (0 : ℝ) hg

lemma hasDerivAt_param (p p' : P) (t : ℝ) :
    HasDerivAt (fun ε : ℝ => (p + ε • p', t)) (p', (0 : ℝ)) 0 :=
  (hasDerivAt_line p p').prodMk (hasDerivAt_const _ _)

lemma hasDerivAt_expr (p p' : P) (t : ℝ) (z a b z' a' b' : Tgt ι) :
    HasDerivAt (fun ε : ℝ => D.expr (p + ε • p') t (z + ε • z') (a + ε • a') (b + ε • b'))
      (D.linExpr p p' t z b z' a' b') 0 := by
  have e0 : p + (0 : ℝ) • p' = p := by rw [zero_smul, add_zero]
  have hq := hasDerivAt_along D.smooth_q (hasDerivAt_param p p' t) (x := (p, t)) (by rw [e0])
  have hqt := hasDerivAt_along D.smooth_qt (hasDerivAt_param p p' t) (x := (p, t)) (by rw [e0])
  have hz : HasDerivAt (fun ε : ℝ => (z + ε • z').2) z'.2 0 := (hasDerivAt_line z.2 z'.2)
  have hJ := hasDerivAt_along D.smooth_J ((hasDerivAt_line p p').prodMk (hq.add hz))
    (x := (p, D.q (p, t) + z.2)) (by simp)
  have hJ0 := hasDerivAt_along D.smooth_J ((hasDerivAt_line p p').prodMk hq)
    (x := (p, D.q (p, t))) (by simp)
  have h1 := hJ.clm_apply (hasDerivAt_line b b')
  have h2 := (hJ.sub hJ0).clm_apply ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk hqt)
  have h3 := (((hasDerivAt_line a a').add h1).add h2).const_smul (1 / 2 : ℝ)
  refine h3.congr_deriv ?_
  simp only [linExpr, zero_smul, add_zero, Pi.add_apply, Pi.sub_apply, Prod.snd_add, Prod.smul_snd]
  congr 1; abel

/-- **The linearization of `𝒟₀`** at `(p, k)` in the direction `(p̂, k̂)`: with `u = (p, q̄ + k̄)`, `û = (p̂, D_p q̄ p̂ + k̂̄)` its values are
`½ [∂_s k̂ + J(u) ∂_t k̂ + (DJ(u) û) ∂_t k + (J(u) - J(p, q̄)) (0, D_p ∂_t q̄ p̂) + (DJ(u) û - DJ(p, q̄)(p̂, D_p q̄ p̂)) (0, ∂_t q̄)]`. -/
theorem vfn_fderiv_crLvl {m : ℕ} (p p' : P) (k k' : Option ι → E m) : ∀ᵐ y ∂cyl, y.1 ∈ I →
    N.vfn (fderiv ℝ (D.crLvl h m) (p, k) (p', k')) y =
      D.linExpr p p' y.2 (M.vfn k y) (N.vfn (fun o => h.dt m (k o)) y) (M.vfn k' y)
        (N.vfn (fun o => h.ds m (k' o)) y) (N.vfn (fun o => h.dt m (k' o)) y) := by
  have hdiff : DifferentiableAt ℝ (D.crLvl h m) (p, k) :=
    (D.contDiff_crLvl h m).differentiable (by simp) _
  -- values along the line
  have hv : ∀ {S : ScBanach} (L : SobModel I S) (w w' : Option ι → S m) (ε : ℝ), ∀ᵐ y ∂cyl, y.1 ∈ I →
      L.vfn (w + ε • w') y = L.vfn w y + ε • L.vfn w' y := by
    intro S L w w' ε
    have h1 : ∀ᵐ y ∂cyl, ∀ o, y.1 ∈ I → L.fn (w o + ε • w' o) y = L.fn (w o) y + ε * L.fn (w' o) y :=
      ae_all_iff.2 fun o => by
        filter_upwards [L.fn_add (w o) (ε • w' o), L.fn_smul ε (w' o)] with y e1 e2 hy
        rw [e1 hy, e2 hy]
    filter_upwards [h1] with y e hy
    rw [SobModel.vfn, SobModel.vfn, SobModel.vfn, ← map_smul, ← map_add]
    exact congrArg (vecE ι) (funext fun o => e o hy)
  have key : ∀ ε : ℝ, ∀ᵐ y ∂cyl, y.1 ∈ I →
      N.vfn (D.crLvl h m ((p, k) + ε • (p', k'))) y = D.expr (p + ε • p') y.2 (M.vfn k y + ε • M.vfn k' y)
        (N.vfn (fun o => h.ds m (k o)) y + ε • N.vfn (fun o => h.ds m (k' o)) y)
        (N.vfn (fun o => h.dt m (k o)) y + ε • N.vfn (fun o => h.dt m (k' o)) y) := by
    intro ε
    have e1 : (fun o => h.ds m ((k + ε • k') o)) = (fun o => h.ds m (k o)) + ε • fun o => h.ds m (k' o) := by
      funext o; simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    have e2 : (fun o => h.dt m ((k + ε • k') o)) = (fun o => h.dt m (k o)) + ε • fun o => h.dt m (k' o) := by
      funext o; simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    filter_upwards [D.vfn_crLvl h (p + ε • p') (k + ε • k'), hv M k k' ε,
      hv N (fun o => h.ds m (k o)) (fun o => h.ds m (k' o)) ε,
      hv N (fun o => h.dt m (k o)) (fun o => h.dt m (k' o)) ε] with y a1 a2 a3 a4 hy
    refine (a1 hy).trans ?_
    rw [a2 hy, e1, e2, a3 hy, a4 hy]
  have h2 : ∀ᵐ y ∂cyl, ∀ i, y.1 ∈ I → N.fn (fderiv ℝ (D.crLvl h m) (p, k) (p', k') i) y =
      (vecE ι).symm (D.linExpr p p' y.2 (M.vfn k y) (N.vfn (fun o => h.dt m (k o)) y) (M.vfn k' y)
        (N.vfn (fun o => h.ds m (k' o)) y) (N.vfn (fun o => h.dt m (k' o)) y)) i := by
    refine ae_all_iff.2 fun i => ?_
    have h3 : fderiv ℝ (D.crLvl h m) (p, k) (p', k') i =
        fderiv ℝ (fun x => D.crLvl h m x i) (p, k) (p', k') := by
      have := (hasFDerivAt_pi'.1 hdiff.hasFDerivAt i).fderiv
      rw [this]; rfl
    rw [h3]
    refine N.fn_fderiv_of_hasDerivAt (h.two_le m) (differentiableAt_pi.1 hdiff i)
      (G := fun ε y => (vecE ι).symm (D.expr (p + ε • p') y.2 (M.vfn k y + ε • M.vfn k' y)
        (N.vfn (fun o => h.ds m (k o)) y + ε • N.vfn (fun o => h.ds m (k' o)) y)
        (N.vfn (fun o => h.dt m (k o)) y + ε • N.vfn (fun o => h.dt m (k' o)) y)) i) (fun ε => ?_)
      (ae_of_all _ fun y _ => ?_)
    · filter_upwards [key ε] with y e hy
      rw [← e hy, SobModel.vfn, ContinuousLinearEquiv.symm_apply_apply]
    · exact hasDerivAt_pi.1 ((vecE ι).symm.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (D.hasDerivAt_expr p p' y.2 _ _ _ _ _ _)) i
  filter_upwards [h2] with y e hy
  apply (vecE ι).symm.injective
  funext i
  rw [← e i hy, SobModel.vfn, ContinuousLinearEquiv.symm_apply_apply]

/-- The derivative of the identity `(T, 0) + J(p, q̄) (0, ∂_t q̄) = 0` with respect to the parameters. -/
lemma isHol_deriv {T : ℝ} (hq : ∀ p, D.IsHol T p) (p p' : P) (t : ℝ) :
    fderiv ℝ D.J (p, D.q (p, t)) (p', fderiv ℝ D.q (p, t) (p', 0)) (0, D.qt (p, t)) +
      D.J (p, D.q (p, t)) (0, fderiv ℝ D.qt (p, t) (p', 0)) = 0 := by
  have e0 : p + (0 : ℝ) • p' = p := by rw [zero_smul, add_zero]
  have h1 := hasDerivAt_along D.smooth_q (hasDerivAt_param p p' t) (x := (p, t)) (by rw [e0])
  have h2 := hasDerivAt_along D.smooth_qt (hasDerivAt_param p p' t) (x := (p, t)) (by rw [e0])
  have h3 := hasDerivAt_along D.smooth_J ((hasDerivAt_line p p').prodMk h1) (x := (p, D.q (p, t))) (by simp)
  have h4 := h3.clm_apply ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk h2)
  have h5 : (fun ε : ℝ => D.J (p + ε • p', D.q (p + ε • p', t)) (0, D.qt (p + ε • p', t))) =
      fun _ => -(T, 0) := funext fun ε => eq_neg_of_add_eq_zero_right (hq (p + ε • p') t)
  rw [h5] at h4
  have h6 := h4.unique (hasDerivAt_const _ _)
  simpa only [zero_smul, add_zero] using h6

/-- **The linearization of `𝒟₀` along solutions**: if `q` is a solution for all parameters, then with `w = q + k` and
`ŵ = (0, D_p q̄ p̂) + k̂` the values are `½ [∂_s k̂ + J(p, w̄) ∂_t ŵ + (DJ(p, w̄)(p̂, ŵ̄)) ∂_t w]`. -/
theorem vfn_fderiv_crLvl_of_isHol {T : ℝ} (hq : ∀ p, D.IsHol T p) {m : ℕ} (p p' : P) (k k' : Option ι → E m) :
    ∀ᵐ y ∂cyl, y.1 ∈ I → N.vfn (fderiv ℝ (D.crLvl h m) (p, k) (p', k')) y =
      (1 / 2 : ℝ) • (N.vfn (fun o => h.ds m (k' o)) y +
        D.J (p, D.q (p, y.2) + (M.vfn k y).2)
          ((0, fderiv ℝ D.qt (p, y.2) (p', 0)) + N.vfn (fun o => h.dt m (k' o)) y) +
        fderiv ℝ D.J (p, D.q (p, y.2) + (M.vfn k y).2)
          (p', fderiv ℝ D.q (p, y.2) (p', 0) + (M.vfn k' y).2)
          ((0, D.qt (p, y.2)) + N.vfn (fun o => h.dt m (k o)) y)) := by
  filter_upwards [D.vfn_fderiv_crLvl h p p' k k'] with y e hy
  rw [e hy]
  have h1 := eq_neg_of_add_eq_zero_left (D.isHol_deriv hq p p' y.2)
  simp only [linExpr, _root_.sub_apply, map_add]
  rw [h1]
  congr 1; abel

end CRData

end SFT.Orbit
