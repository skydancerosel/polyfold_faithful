import SFT.Building.CREndForms
import SFT.Building.CoreEstimate

/-!
# Operators of first order at an end, with smooth coefficients of both derivatives

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 11.2 and §18.3.

In coordinates of the space of maps and of the fibres, the Cauchy–Riemann section near a puncture which is not glued has the form
`(p, h) ↦ A(p, t, v) ∂_s v + B(p, t, v) ∂_t v + g(p, t, v)`, `v(s, t) = h(s, t) - h(x)`, with smooth coefficients which do not depend on `s`, and `g(p, t, 0) = 0`. In `exists_endForm` the coefficient of `∂_s` is constant.

* `EndCoef`: the coefficients `A`, `B`, `g`; `EndCoef.expr`: the expression; `EndCoef.example`: the coefficients of `v ↦ ∂_s v + ∂_t v`.
* **`exists_endForm₁`**: the operator with values in the forms is `C^∞` on every level, jointly in the parameters and in `h`.
* **`CoreLocalAt.of_endCoef`**: the estimate near an end where the form has such values.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (S1)
open SFT.Orbit

noncomputable section

namespace SFT.EndSystem

/-- **The coefficients of an operator of first order at an end.** -/
structure EndCoef (P V G : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup G] [NormedSpace ℝ G] where
  A : P × ℝ × V → V →L[ℝ] G
  B : P × ℝ × V → V →L[ℝ] G
  g : P × ℝ × V → G
  smooth_A : ContDiff ℝ ∞ A
  smooth_B : ContDiff ℝ ∞ B
  smooth_g : ContDiff ℝ ∞ g
  per_A : ∀ p t v, A (p, t + 1, v) = A (p, t, v)
  per_B : ∀ p t v, B (p, t + 1, v) = B (p, t, v)
  per_g : ∀ p t v, g (p, t + 1, v) = g (p, t, v)
  zero_g : ∀ p t, g (p, t, 0) = 0

variable {P V G : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The expression** `A(p, t, v) a + B(p, t, v) b + g(p, t, v)`. -/
def EndCoef.expr (D : EndCoef P V G) (p : P) (t : ℝ) (v a b : V) : G := D.A (p, t, v) a + D.B (p, t, v) b + D.g (p, t, v)

/-- **Example**: `∂_s v + ∂_t v`. -/
def EndCoef.example (P V : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] : EndCoef P V V where
  A _ := ContinuousLinearMap.id ℝ V
  B _ := ContinuousLinearMap.id ℝ V
  g _ := 0
  smooth_A := contDiff_const
  smooth_B := contDiff_const
  smooth_g := contDiff_const
  per_A _ _ _ := rfl
  per_B _ _ _ := rfl
  per_g _ _ _ := rfl
  zero_g _ _ := rfl

variable [FiniteDimensional ℝ P]

section Level

variable {I J : Set ℝ} {E F : ScBanach} {M : SobModel I E} {N : SobModel I F} {ι κ : Type} [Fintype ι] [Fintype κ]
  {A B : κ → ι → P × ℝ × (ι → ℝ) → ℝ} {g : κ → P × ℝ × (ι → ℝ) → ℝ} (hA : ∀ i j, SmT (A i j)) (hB : ∀ i j, SmT (B i j)) (hg : ∀ i, Nem (g i)) (h : DerivPair M N)

/-- The operator in coordinates, on level `m`. -/
def ecLvl (m : ℕ) (x : P × (ι → E m)) : κ → F m := fun i =>
  M.mulComp N (hA i) (h.three_le m) (h.two_le m) (Nat.le_of_succ_le (h.succ_le m)) (x.1, x.2, fun j => h.ds m (x.2 j)) +
  M.mulComp N (hB i) (h.three_le m) (h.two_le m) (Nat.le_of_succ_le (h.succ_le m)) (x.1, x.2, fun j => h.dt m (x.2 j)) +
  N.comp (hg i) (h.two_le m) (x.1, fun l => h.incl m (x.2 l))

theorem contDiff_ecLvl (m : ℕ) : ContDiff ℝ ∞ (ecLvl hA hB hg h m) := by
  refine contDiff_pi.2 fun i => ?_
  have hc : ∀ o, ContDiff ℝ ∞ fun x : P × (ι → E m) => x.2 o := fun o => (contDiff_apply ℝ (E m) o).comp contDiff_snd
  refine (((M.contDiff_mulComp N (hA i) _ _ _).comp (contDiff_fst.prodMk (contDiff_snd.prodMk (contDiff_pi.2 fun j => (h.ds m).contDiff.comp (hc j))))).add
    ((M.contDiff_mulComp N (hB i) _ _ _).comp (contDiff_fst.prodMk (contDiff_snd.prodMk (contDiff_pi.2 fun j => (h.dt m).contDiff.comp (hc j)))))).add
    ((N.contDiff_comp (hg i) (h.two_le m)).comp (contDiff_fst.prodMk (contDiff_pi.2 fun l => (h.incl m).contDiff.comp (hc l))))

/-- The values, almost everywhere. -/
theorem fn_ecLvl {m : ℕ} (p : P) (k : ι → E m) (i : κ) : ∀ᵐ y ∂Polyfold.CylinderSobolev.cyl, y.1 ∈ I → N.fn (ecLvl hA hB hg h m (p, k) i) y =
    ∑ j, A i j (p, y.2, fun l => M.fn (k l) y) * N.fn (h.ds m (k j)) y + ∑ j, B i j (p, y.2, fun l => M.fn (k l) y) * N.fn (h.dt m (k j)) y + g i (p, y.2, fun l => M.fn (k l) y) := by
  have h0 : ∀ᵐ y ∂Polyfold.CylinderSobolev.cyl, ∀ l, y.1 ∈ I → N.fn (h.incl m (k l)) y = M.fn (k l) y := ae_all_iff.2 fun l => h.fn_incl _
  let a := M.mulComp N (hA i) (h.three_le m) (h.two_le m) (Nat.le_of_succ_le (h.succ_le m)) (p, k, fun j => h.ds m (k j))
  let b := M.mulComp N (hB i) (h.three_le m) (h.two_le m) (Nat.le_of_succ_le (h.succ_le m)) (p, k, fun j => h.dt m (k j))
  let c := N.comp (hg i) (h.two_le m) (p, fun l => h.incl m (k l))
  filter_upwards [N.fn_add (a + b) c, N.fn_add a b, M.fn_mulComp N (hA i) (h.three_le m) (h.two_le m) (Nat.le_of_succ_le (h.succ_le m)) (p, k, fun j => h.ds m (k j)),
    M.fn_mulComp N (hB i) (h.three_le m) (h.two_le m) (Nat.le_of_succ_le (h.succ_le m)) (p, k, fun j => h.dt m (k j)), N.fn_comp (hg i) (h.two_le m) (p, fun l => h.incl m (k l)), h0] with y e1 e2 e3 e4 e5 e6 hy
  have e7 : (fun l => N.fn (h.incl m (k l)) y) = fun l => M.fn (k l) y := funext fun l => e6 l hy
  refine (e1 hy).trans ?_
  rw [e2 hy, e3 hy, e4 hy, e5 hy]
  simp only [e7]

theorem toBase_ecLvl (m : ℕ) (p : P) (k : ι → E m) (i : κ) : F.toBase m (ecLvl hA hB hg h m (p, k) i) = ecLvl hA hB hg h 0 (p, fun l => E.toBase m (k l)) i := by
  refine (N.ext_iff _ _).2 ?_
  have h1 : ∀ᵐ y ∂Polyfold.CylinderSobolev.cyl, ∀ i, y.1 ∈ I → N.fn (h.ds 0 (E.toBase m (k i))) y = N.fn (h.ds m (k i)) y ∧ N.fn (h.dt 0 (E.toBase m (k i))) y = N.fn (h.dt m (k i)) y :=
    ae_all_iff.2 fun i => h.fn_toBase_deriv (k i)
  have h2 : ∀ᵐ y ∂Polyfold.CylinderSobolev.cyl, ∀ i, y.1 ∈ I → M.fn (m := 0) (E.toBase m (k i)) y = M.fn (k i) y := ae_all_iff.2 fun i => M.fn_toBase (k i)
  filter_upwards [N.fn_toBase (ecLvl hA hB hg h m (p, k) i), fn_ecLvl hA hB hg h p k i, fn_ecLvl hA hB hg h (m := 0) p (fun l => E.toBase m (k l)) i, h1, h2] with y e1 e2 e3 e4 e5 hy
  refine (e1 hy).trans ((e2 hy).trans (Eq.trans ?_ (e3 hy).symm))
  have e6 : (fun l => M.fn (m := 0) (E.toBase m (k l)) y) = fun l => M.fn (k l) y := funext fun l => e5 l hy
  rw [e6]
  simp only [(e4 _ hy).1, (e4 _ hy).2]

/-- **The values**, at every point. -/
theorem fnC_ecLvl (hI : HalfSet I J) {m : ℕ} (hk : 2 ≤ M.k m) (p : P) (k : ι → E m) (i : κ) (s : J) (t : ℝ) : fnC J N (h.two_le m) (ecLvl hA hB hg h m (p, k) i) (s, (t : S1)) =
    ∑ j, A i j (p, t, fun l => fnC J M hk (k l) (s, (t : S1))) * fnC J N (h.two_le m) (h.ds m (k j)) (s, (t : S1)) +
      ∑ j, B i j (p, t, fun l => fnC J M hk (k l) (s, (t : S1))) * fnC J N (h.two_le m) (h.dt m (k j)) (s, (t : S1)) + g i (p, t, fun l => fnC J M hk (k l) (s, (t : S1))) := by
  have hc : ∀ (E₁ : ScBanach) (M₁ : SobModel I E₁) (hk₁ : 2 ≤ M₁.k m) (w : E₁ m), Continuous fun x : J × ℝ => fnC J M₁ hk₁ w (x.1, (x.2 : S1)) := fun E₁ M₁ hk₁ w =>
    (continuous_restrC (J := J) (M₁.δ_nonneg m) hk₁ (M₁.lift w)).comp (continuous_fst.prodMk ((AddCircle.continuous_mk' 1).comp continuous_snd))
  have hz : Continuous fun x : J × ℝ => ((p, x.2, fun l => fnC J M hk (k l) (x.1, (x.2 : S1))) : P × ℝ × (ι → ℝ)) := continuous_const.prodMk (continuous_snd.prodMk (continuous_pi fun l => hc E M hk (k l)))
  refine fnC_eq_of_ae_lift N hI (h.two_le m) _ (f := fun s t => ∑ j, A i j (p, t, fun l => fnC J M hk (k l) (s, (t : S1))) * fnC J N (h.two_le m) (h.ds m (k j)) (s, (t : S1)) +
      ∑ j, B i j (p, t, fun l => fnC J M hk (k l) (s, (t : S1))) * fnC J N (h.two_le m) (h.dt m (k j)) (s, (t : S1)) + g i (p, t, fun l => fnC J M hk (k l) (s, (t : S1)))) ?_ ?_ ?_ s t
  · exact ((continuous_finsetSum _ fun j _ => ((hA i j).smooth.continuous.comp hz).mul (hc F N _ _)).add (continuous_finsetSum _ fun j _ => ((hB i j).smooth.continuous.comp hz).mul (hc F N _ _))).add ((hg i).smooth.continuous.comp hz)
  · intro s t
    have h1 : ((t + 1 : ℝ) : S1) = (t : S1) := AddCircle.coe_add_period 1 t
    simp only [h1, (hA _ _).periodic, (hB _ _).periodic, (hg _).periodic]
  · have hrep : ∀ (E₁ : ScBanach) (M₁ : SobModel I E₁) (hk₁ : 2 ≤ M₁.k m) (w : ι → E₁ m), ∀ᵐ y ∂Polyfold.CylinderSobolev.cyl, ∀ j, ∀ hy : y.1 ∈ I, M₁.fn (w j) y = fnC J M₁ hk₁ (w j) (⟨y.1, hI.sub hy⟩, (y.2 : S1)) := fun E₁ M₁ hk₁ w =>
      ae_all_iff.2 fun j => (repC_ae hk₁ (M₁.lift (w j))).mono fun y h2 _ => h2
    filter_upwards [fn_ecLvl hA hB hg h p k i, hrep E M hk k, hrep F N (h.two_le m) fun j => h.ds m (k j), hrep F N (h.two_le m) fun j => h.dt m (k j)] with y e1 e2 e3 e4 hy
    have e5 : (fun l => M.fn (k l) y) = fun l => fnC J M hk (k l) (⟨y.1, hI.sub hy⟩, (y.2 : S1)) := funext fun l => e2 l hy
    refine (e1 hy).trans ?_
    rw [e5]
    simp only [e3 _ hy, e4 _ hy]

end Level

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ G] {X : NodedSurface} {W : EndSystem X} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The operator of first order with values in the forms**: `η` is anti-linear with `η(∂_s) = κ(z) (A(p, t, v) ∂_s v + B(p, t, v) ∂_t v + g(p, t, v))`, `v = h - h(x)`, `z = e^{-2π(s+it)}`. It is `C^∞` on every level, jointly in the parameters and in `h`. -/
theorem exists_endForm₁ (B : W.EndBundle F) (h : W.IsDisk φ x) (hx : x ∈ W.pts) {κ : ℂ → ℝ} (hκ : W.IsCut x κ) (D : EndCoef P V F) :
    ∃ N : ∀ m, P × (W.sp V 3 (Nat.le_succ 2)) m → (B.sp 2 le_rfl) m, SmoothLevels (W.sp V 3 (Nat.le_succ 2)) (B.sp 2 le_rfl) univ N ∧ ∀ m p u, ∀ q : ℝ × ℝ, 0 ≤ q.1 →
      B.ev le_rfl m (X.polar φ q) (N m (p, u)) = B.antiForm φ (X.polar φ q) (κ (expPolar q) • D.expr p q.2 (endRd W (Nat.le_succ 2) φ x 1 u q)
        (fderiv ℝ (endRd W (Nat.le_succ 2) φ x 1 u) q (1, 0)) (fderiv ℝ (endRd W (Nat.le_succ 2) φ x 1 u) q (0, 1))) := by
  classical
  let δ : ℕ → ℝ := fun m => W.w m x
  have hδ0 : 0 ≤ δ 0 := W.w_nonneg 0 x
  have hδ : StrictMono δ := W.mono x
  let M₁ := SobModel.restr 3 δ hδ0 hδ (Ioi 0) measurableSet_Ioi
  let M₀ := SobModel.restr 2 δ hδ0 hδ (Ioi 0) measurableSet_Ioi
  have hk1 : ∀ m, 2 ≤ M₁.k m := fun m => show 2 ≤ 3 + m by omega
  have hk0 : ∀ m, 2 ≤ M₀.k m := fun m => show 2 ≤ 2 + m by omega
  have hD : DerivPair M₁ M₀ := derivPair_restr le_rfl δ hδ0 hδ isOpen_Ioi
  let e : V ≃L[ℝ] (Fin (finrank ℝ V) → ℝ) := (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
  let e' : F ≃L[ℝ] (Fin (finrank ℝ F) → ℝ) := (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv
  -- the coefficients in coordinates
  let rd : P × ℝ × (Fin (finrank ℝ V) → ℝ) → P × ℝ × V := fun y => (y.1, y.2.1, e.symm y.2.2)
  have hrd : ContDiff ℝ ∞ rd := contDiff_fst.prodMk (contDiff_snd.fst.prodMk (e.symm.contDiff.comp contDiff_snd.snd))
  let mat : (P × ℝ × V → V →L[ℝ] F) → Fin (finrank ℝ F) → Fin (finrank ℝ V) → P × ℝ × (Fin (finrank ℝ V) → ℝ) → ℝ := fun A i j y => e' (A (rd y) (e.symm (Pi.single j 1))) i
  have hmat : ∀ A : P × ℝ × V → V →L[ℝ] F, ContDiff ℝ ∞ A → (∀ p t v, A (p, t + 1, v) = A (p, t, v)) → ∀ i j, SmT (mat A i j) := fun A h1 h2 i j =>
    { smooth := contDiff_pi.1 (e'.contDiff.comp ((h1.comp hrd).clm_apply contDiff_const)) i
      periodic := fun p t z => congrArg (fun T : V →L[ℝ] F => e' (T (e.symm (Pi.single j 1))) i) (h2 p t _) }
  have hsum : ∀ (A : P × ℝ × V → V →L[ℝ] F) i y (a : V), ∑ j, mat A i j y * e a j = e' (A (rd y) a) i := fun A i y a => by
    have h1 : a = ∑ j, e a j • e.symm (Pi.single j 1) := by
      apply e.injective
      rw [map_sum]
      simp only [map_smul, e.apply_symm_apply]
      funext o
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [h1]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mat]
    exact Finset.sum_congr rfl fun o _ => mul_comm _ _
  have hA := hmat D.A D.smooth_A D.per_A
  have hB := hmat D.B D.smooth_B D.per_B
  let g : Fin (finrank ℝ F) → P × ℝ × (Fin (finrank ℝ V) → ℝ) → ℝ := fun i y => e' (D.g (rd y)) i
  have hg : ∀ i, Nem (g i) := fun i =>
    { smooth := contDiff_pi.1 (e'.contDiff.comp (D.smooth_g.comp hrd)) i
      periodic := fun p t z => congrArg (fun v : F => e' v i) (D.per_g p t _)
      zero := fun p t => by
        have h1 : D.g (rd (p, t, 0)) = 0 := by change D.g (p, t, e.symm 0) = 0; rw [map_zero, D.zero_g]
        change e' (D.g (rd (p, t, 0))) i = 0
        rw [h1, map_zero]; rfl }
  obtain ⟨ρ, h1⟩ := exists_resOp h isSide_pos hk1 e (Nat.le_succ 2) hx (fun m => le_rfl) fun m => le_rfl
  obtain ⟨O⟩ := exists_formOps B h hx hκ isSide_pos hk0 e' le_rfl (fun m => rfl) fun m => rfl
  refine ⟨fun m z => O.η m (ecLvl hA hB hg hD m (z.1, ρ m z.2)), ⟨fun m => ?_, fun m p _ u => ?_⟩, fun m p u q hq => ?_⟩
  · exact ((O.η m).contDiff.comp ((contDiff_ecLvl hA hB hg hD m).comp (contDiff_fst.prodMk ((ρ m).contDiff.comp contDiff_snd)))).contDiffOn
  · refine (O.η.toBase_comm m _).trans (congrArg (O.η 0) ?_)
    refine (finPiScale_toBase (fun _ : Fin (finrank ℝ F) => (Neck.scRestrOff 2 δ hδ0 hδ (Ioi 0) measurableSet_Ioi).toScScale) m _).trans (funext fun i => ?_)
    refine (toBase_ecLvl hA hB hg hD m p (ρ m u) i).trans ?_
    have e2 : (fun l => (Neck.scRestrOff 3 δ hδ0 hδ (Ioi 0) measurableSet_Ioi).toBase m (ρ m u l)) = ρ 0 ((W.sp V 3 (Nat.le_succ 2)).toBase m u) :=
      (finPiScale_toBase (fun _ : Fin (finrank ℝ V) => (Neck.scRestrOff 3 δ hδ0 hδ (Ioi 0) measurableSet_Ioi).toScScale) m _).symm.trans (ρ.toBase_comm m u)
    rw [e2]
  obtain ⟨w, hw, hw'⟩ := O.η_apply m (ecLvl hA hB hg hD m (p, ρ m u)) q hq
  refine hw.trans (congrArg _ ?_)
  rcases hq.eq_or_lt with h0 | hq
  · have hz : κ (expPolar q) = 0 := hκ.zero _ (by rw [GWMemoir.norm_expPolar, ← h0]; simp)
    refine e'.injective (funext fun j => ?_)
    rw [hw' hq j, hz, zero_mul, mul_zero, zero_smul, map_zero]; rfl
  let s₀ : Ici (0 : ℝ) := ⟨q.1, hq.le⟩
  have hsI : s₀.1 ∈ Ioi (0 : ℝ) := hq
  let K : Fin (finrank ℝ V) → Neck.scRestrOff 3 δ hδ0 hδ (Ioi 0) measurableSet_Ioi m := ρ m u
  let v : ℝ × ℝ → V := endRd W (Nat.le_succ 2) φ x 1 u
  have hG : ∀ o (s : Ici (0 : ℝ)) (t : ℝ), fnC (Ici 0) M₁ (hk1 m) (K o) (s, (t : S1)) = e (v (s, t)) o := fun o s t => h1 m u o s t
  have hdG : DifferentiableAt ℝ v q := differentiableAt_endRd (Nat.le_succ 2) le_rfl h u (by rw [one_mul]; exact hq.le)
  have hdo' : ∀ o w, fderiv ℝ (fun y => e (v y) o) q w = e (fderiv ℝ v q w) o := fun o w => by
    have h4 := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (finrank ℝ V) => ℝ) o).comp e.toContinuousLinearMap).hasFDerivAt.comp q hdG.hasFDerivAt).fderiv
    exact congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L w) h4
  have ha : ∀ o, fnC (Ici 0) M₀ (hk0 m) (hD.ds m (K o)) (s₀, (q.2 : S1)) = e (fderiv ℝ v q (1, 0)) o := fun o =>
    (fnC_deriv hD isSide_pos.half (hk1 m) (K o) (G := fun y => e (v y) o) (fun s t _ => hG o s t) s₀ hsI q.2).1.trans (hdo' o _)
  have hb : ∀ o, fnC (Ici 0) M₀ (hk0 m) (hD.dt m (K o)) (s₀, (q.2 : S1)) = e (fderiv ℝ v q (0, 1)) o := fun o =>
    (fnC_deriv hD isSide_pos.half (hk1 m) (K o) (G := fun y => e (v y) o) (fun s t _ => hG o s t) s₀ hsI q.2).2.trans (hdo' o _)
  refine e'.injective (funext fun i => ?_)
  have h8 : fnC (Ici 0) M₀ (hk0 m) (ecLvl hA hB hg hD m (p, K) i) (s₀, (q.2 : S1)) = e' (D.expr p q.2 (v q) (fderiv ℝ v q (1, 0)) (fderiv ℝ v q (0, 1))) i := by
    refine (fnC_ecLvl hA hB hg hD isSide_pos.half (hk1 m) p K i s₀ q.2).trans ?_
    have h9 : (fun l => fnC (Ici 0) M₁ (hk1 m) (K l) (s₀, (q.2 : S1))) = e (v q) := funext fun l => hG l s₀ q.2
    have h10 : rd (p, q.2, e (v q)) = (p, q.2, v q) := by change (p, q.2, e.symm (e (v q))) = _; rw [e.symm_apply_apply]
    rw [h9]
    simp only [ha, hb]
    rw [hsum, hsum, EndCoef.expr, map_add, map_add, Pi.add_apply, Pi.add_apply]
    simp only [g, h10]
  have h9 := hw' hq.le i
  simp only [one_mul] at h9
  rw [h9, map_smul, Pi.smul_apply, smul_eq_mul]
  exact congrArg (κ (expPolar q) * ·) h8

end SFT.EndSystem

namespace SFT

open EndSystem

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {m : ℕ} {G : Type*} [TopologicalSpace G] {b₀ : G} {hB : B.IsMatched} {C Λ : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {θ : G → Λ}

/-- **An end which is not glued, with smooth coefficients of both derivatives**: in the polar coordinates at `y ∈ W.pts`, for `s ≥ s₁`, the form `f_b(c, x)` has the value `A(p, t, v) ∂_s v + B(p, t, v) ∂_t v + g(p, t, v)` on `∂_s`, `v = u - u(y)`,
where `(p, u) = π(θ(b), c) + (0, R x)`, with a continuous linear map `R` and a map `π` which is strictly differentiable at the centre. -/
theorem CoreLocalAt.of_endCoef (hθ : ContinuousAt θ b₀) {f : G → C × (EndBundle.sec hB 3 (Nat.le_succ 2)) m → (B.sp 2 le_rfl) m} {y : X.S} (hy : y ∈ W.pts) {φ : OpenPartialHomeomorph X.S ℂ} (hφ : W.IsDisk φ y)
    {P V : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (D : EndCoef P V F) {π : Λ × C → P × (W.sp V 3 (Nat.le_succ 2)) m} {π' : Λ × C →L[ℝ] P × (W.sp V 3 (Nat.le_succ 2)) m}
    (hπ : HasStrictFDerivAt π π' (θ b₀, 0)) (R : (EndBundle.sec hB 3 (Nat.le_succ 2)) m →L[ℝ] (W.sp V 3 (Nat.le_succ 2)) m) {s₁ : ℝ}
    (e : ∃ ε > 0, ∀ᶠ b in 𝓝 b₀, ∀ x : C × (EndBundle.sec hB 3 (Nat.le_succ 2)) m, ‖x‖ < ε → ∀ q : ℝ × ℝ, 0 ≤ q.1 → s₁ ≤ q.1 →
      B.ev le_rfl m (X.polar φ q) (f b x) = B.antiForm φ (X.polar φ q) (D.expr (π (θ b, x.1)).1 q.2 (endRd W (Nat.le_succ 2) φ y 1 ((π (θ b, x.1)).2 + R x.2) q)
        (fderiv ℝ (endRd W (Nat.le_succ 2) φ y 1 ((π (θ b, x.1)).2 + R x.2)) q (1, 0)) (fderiv ℝ (endRd W (Nat.le_succ 2) φ y 1 ((π (θ b, x.1)).2 + R x.2)) q (0, 1)))) : CoreLocalAt B le_rfl m b₀ f y := by
  obtain ⟨N, hN, hNv⟩ := exists_endForm₁ B hφ hy (isCut_neckCut hy) D
  have h1 : φ ⁻¹' ball 0 (min (Real.exp (-2 * Real.pi)) (Real.exp (-2 * Real.pi * s₁))) ∈ 𝓝 y :=
    (φ.continuousAt hφ.hol.1).preimage_mem_nhds (by rw [hφ.hol.2.1]; exact ball_mem_nhds _ (by positivity))
  obtain ⟨U, hU, hUo, hyU⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem h1 (φ.open_source.mem_nhds hφ.hol.1))
  obtain ⟨ε, hε, he⟩ := e
  refine CoreLocalAt.of_smoothLevels hθ isOpen_univ hN hπ (mem_univ _) R hUo hyU ⟨ε, hε, he.mono fun b hb x hx z hz => ?_⟩
  by_cases hzy : z = y
  · subst hzy
    rw [(B.ev_mem_forms _).1.zero z hy, (B.ev_mem_forms _).1.zero z hy]
  obtain ⟨hz1, hz2⟩ := hU hz
  have hz3 : ‖φ z‖ < min (Real.exp (-2 * Real.pi)) (Real.exp (-2 * Real.pi * s₁)) := mem_ball_zero_iff.1 hz1
  obtain ⟨q, hq, rfl⟩ := hφ.exists_polar (y := z) ⟨φ z, mem_closedBall_zero_iff.2 ((hz3.le.trans (min_le_left _ _)).trans (Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos]))), φ.left_inv hz2⟩ hzy
  rw [hφ.apply_polar hq] at hz3
  have hq1 : s₁ ≤ q.1 := by
    have h2 := hz3.trans_le (min_le_right _ _)
    rw [GWMemoir.norm_expPolar, Real.exp_lt_exp] at h2
    nlinarith [Real.pi_pos]
  have h3 := hNv m (π (θ b, x.1) + (0, R x.2)).1 (π (θ b, x.1) + (0, R x.2)).2 q hq
  rw [hb x hx q hq hq1]
  refine Eq.trans ?_ h3.symm
  rw [neckCut_eq_one (hz3.le.trans (min_le_left _ _)), one_smul, Prod.fst_add, Prod.snd_add, add_zero]

end SFT
