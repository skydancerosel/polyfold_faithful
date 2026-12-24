import SFT.Building.CRFirstOrder
import SFT.Building.EndCoefficients
import SFT.Fredholm.EndModel

/-!
# The model operator of one end, on functions

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §6.3, §11. `V` is a vector space with a complex structure `J₀`, `S(t)` a
loop of symmetric maps, `0 < d < Δ`, and `-J₀ ∂_t - S(t)` has no eigenvalue in `(-Δ, 0)`. The operator `∂_s + J₀ ∂_t + S(t) + κ(s)`, `κ = 0` for `s > 1`, is an
isomorphism `H^{k+1,d} → H^{k,d}` on the cylinder with the weight `e^{d|s|}` (`SFT.Fredholm.endIso`). The same model serves for the punctures, for
the nodes (`S = 0`), and for small discs away from the punctures and the nodes, read in the polar coordinates about a point next to the disc.

* `val u`, `pval u`: the continuous representative of a tuple `u ∈ (H^{k,d})^n`, with values in `V`, on the cylinder and on `ℂ`;
  `exists_val`: the functions which occur.
* **`model`**, **`val_model`**: the isomorphism and its values; `model_incl`: it does not depend on the level.
* `exists_clm`: continuous linear maps between Banach spaces of functions, by the closed graph theorem.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (IsSymm IsLoopSmooth)
open GWMemoir.Neck (stdCutoff isCutoff_stdCutoff)

local notation "S¹" => AddCircle (1 : ℝ)
local notation "μc" => Polyfold.CylinderSobolev.cyl

noncomputable section

namespace SFT

/-- **Operators between Banach spaces of functions**: `f`, `g` are continuous evaluations, those of `g` separate the points, and every function
`f_· x` occurs in the second space. -/
theorem exists_clm {E E' V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
    [NormedAddCommGroup V] [NormedSpace ℝ V] {Y : Type*} (f : Y → E →L[ℝ] V) (g : Y → E' →L[ℝ] V) (hg : ∀ x x', (∀ y, g y x = g y x') → x = x')
    (h : ∀ x, ∃ x', ∀ y, g y x' = f y x) : ∃ L : E →L[ℝ] E', ∀ x y, g y (L x) = f y x := by
  choose A hA using h
  let L : E →ₗ[ℝ] E' :=
    { toFun := A
      map_add' := fun x x' => hg _ _ fun y => by simp only [map_add, hA]
      map_smul' := fun c x => hg _ _ fun y => by simp only [map_smul, hA, RingHom.id_apply] }
  have hL : ∀ x y, g y (L x) = f y x := hA
  have hcl : IsClosed {q : E × E' | q.2 = L q.1} := by
    have h3 : {q : E × E' | q.2 = L q.1} = ⋂ y, {q | g y q.2 = f y q.1} := by
      ext q; simp only [mem_iInter, mem_ofPred_eq]
      exact ⟨fun h y => by rw [h, hL], fun h => hg _ _ fun y => by rw [h, hL]⟩
    rw [h3]
    exact isClosed_iInter fun y => isClosed_eq ((g y).continuous.comp continuous_snd) ((f y).continuous.comp continuous_fst)
  exact ⟨⟨L, L.continuous_of_isClosed_graph (by convert hcl using 1; ext q; simp [LinearMap.mem_graph_iff])⟩, hL⟩

namespace Mdl

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- The basis in which the tuples are taken. -/
abbrev bas (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : OrthonormalBasis (Fin (finrank ℝ V)) ℝ V := stdOrthonormalBasis ℝ V

/-- The space `H^{k,d}(ℝ × S¹, V)`. -/
abbrev Sp (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (k : ℕ) {d : ℝ} (hd : 0 ≤ d) : Type :=
  Fin (finrank ℝ V) → Polyfold.CylinderSobolev.H k hd

/-- The value at a point of the cylinder. -/
def valL (hk : 2 ≤ k) (p : ℝ × ℝ) : Sp V k hd →L[ℝ] V :=
  ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (bas V i)) ∘L evL hk p ∘L ContinuousLinearMap.proj i

/-- **The continuous representative**, with values in `V`. -/
def val (hk : 2 ≤ k) (u : Sp V k hd) (p : ℝ × ℝ) : V := valL hk p u

lemma val_eq (hk : 2 ≤ k) (u : Sp V k hd) (p : ℝ × ℝ) : val hk u p = ∑ i, evC hk (u i) p • bas V i := by
  simp only [val, valL, sum_apply]; rfl

lemma inner_val (hk : 2 ≤ k) (u : Sp V k hd) (p : ℝ × ℝ) (i) : ⟪bas V i, val hk u p⟫ = evC hk (u i) p := by
  classical
  rw [val_eq, inner_sum, Finset.sum_eq_single i (fun j _ hj => by rw [inner_smul_right, (bas V).inner_eq_zero hj.symm, mul_zero]) (by simp), inner_smul_right,
    (bas V).inner_eq_one, mul_one]

/-- The value at a point of `ℂ`; `0` at `0`. -/
def pvalL (hk : 2 ≤ k) (z : ℂ) : Sp V k hd →L[ℝ] V :=
  ∑ i, (ContinuousLinearMap.toSpanSingleton ℝ (bas V i)) ∘L plL hk z ∘L ContinuousLinearMap.proj i

/-- The function `e^{-2π(s+it)} ↦ u(s,t)`, with the value `0` at `0`. -/
def pval (hk : 2 ≤ k) (u : Sp V k hd) (z : ℂ) : V := pvalL hk z u

lemma pval_eq (hk : 2 ≤ k) (u : Sp V k hd) (z : ℂ) : pval hk u z = ∑ i, plV hk (u i) z • bas V i := by
  simp [pval, pvalL, sum_apply, plL_apply]

lemma pval_expPolar (hk : 2 ≤ k) (u : Sp V k hd) (p : ℝ × ℝ) : pval hk u (expPolar p) = val hk u p := by
  simp only [pval_eq, val_eq, plV_expPolar]

lemma pval_zero (hk : 2 ≤ k) (u : Sp V k hd) : pval hk u 0 = 0 := by simp [pval_eq, plV_zero]

lemma val_injective (hk : 2 ≤ k) {u v : Sp V k hd} (h : ∀ p, val hk u p = val hk v p) : u = v :=
  funext fun i => evC_injective hk (funext fun p => by rw [← inner_val, ← inner_val, h])

lemma val_per (hk : 2 ≤ k) (u : Sp V k hd) (s t : ℝ) : val hk u (s, t + 1) = val hk u (s, t) := by simp only [val_eq, evC_per]

lemma continuous_val (hk : 2 ≤ k) (u : Sp V k hd) : Continuous (val hk u) := by
  rw [show val hk u = _ from funext (val_eq hk u)]
  exact continuous_finsetSum _ fun i _ => (continuous_evC hk _).smul continuous_const

lemma end_val (hk : 2 ≤ k) (u : Sp V k hd) : P1WiEnd k d (val hk u) := by
  have h1 : EndClass k d (fun p => ∑ i, evC hk (u i) p • bas V i) (∑ _i : Fin (finrank ℝ V), (0 : V)) :=
    EndClass.sum _ hd fun i _ => by
      have h2 : EndClass k d (evC hk (u i)) 0 := P1WiEnd.congr (end_evC hk (u i)) (s₁ := 0) fun p _ => (sub_zero _).symm
      simpa using h2.clm (ContinuousLinearMap.toSpanSingleton ℝ (bas V i))
  refine P1WiEnd.congr h1 (s₁ := 0) fun p _ => ?_
  simp only [Finset.sum_const_zero, sub_zero, val_eq]

lemma sobInvAt_pval (hk : 2 ≤ k) (u : Sp V k hd) {z : ℂ} (hz : z ≠ 0) : SobInvAt sobInv_Lℂ k (pval hk u) z := by
  rw [show pval hk u = _ from funext (pval_eq hk u)]
  have key : ∀ s : Finset (Fin (finrank ℝ V)), SobInvAt sobInv_Lℂ k (fun z => ∑ i ∈ s, plV hk (u i) z • bas V i) z := fun s => by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using sobInvAt_const sobInv_Lℂ (0 : V) z
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (gwIsoIR_sobInvAt_clm (sobInvAt_plV hk (u i) hz) (ContinuousLinearMap.toSpanSingleton ℝ (bas V i))).add ih
  exact key _

/-- **The functions which occur**, among those which vanish for `s ≤ a`. -/
theorem exists_val (hk : 2 ≤ k) {g : ℝ × ℝ → V} (hper : ∀ s t, g (s, t + 1) = g (s, t)) (hg : ∀ p, SobInvAt saGL k g p) {a : ℝ}
    (h0 : ∀ p : ℝ × ℝ, p.1 ≤ a → g p = 0) (he : P1WiEnd k d g) : ∃ u : Sp V k hd, ∀ p, val hk u p = g p := by
  choose u hu using fun i => exists_H_of_end (hd := hd) hk (G := fun p => ⟪bas V i, g p⟫) (fun s t => by rw [hper])
    (fun p => gwIsoIR_sobInvAt_clm (hg p) (innerSL ℝ (bas V i))) (a := a) (fun p hp => by rw [h0 p hp, inner_zero_right]) (he.clm (innerSL ℝ (bas V i)))
  exact ⟨u, fun p => by simp only [val_eq, hu]; exact (bas V).sum_repr' (g p)⟩

/-! ## The model -/

variable {J₀ : ComplexStr V} {S : C(S¹, V →L[ℝ] V)} {Δ : ℝ}

/-- The function `κ`, which vanishes for `s > 1`. -/
def kp (Δ : ℝ) : ℝ → ℝ := SFT.Fredholm.kap stdCutoff (-Δ) 0

lemma kp_zero {s : ℝ} (hs : 1 < s) : kp Δ s = 0 := by
  rw [kp, (SFT.Fredholm.expEnds_kap isCutoff_stdCutoff (-Δ) 0).right s hs]; simp

lemma contDiff_kp : ContDiff ℝ ∞ (kp Δ) := (SFT.Fredholm.expEnds_kap isCutoff_stdCutoff (-Δ) 0).smooth

/-- **The model** `∂_s + J₀ ∂_t + S(t) + κ(s) : H^{k+1,d} → H^{k,d}`, an isomorphism. -/
def model (hS : IsSymm S) (hs : IsLoopSmooth S) (hA : ∀ μ ∈ specSet (SFT.Fredholm.asymOp J₀ S), μ ∉ Ioo (-Δ) 0) (k : ℕ) (h0 : 0 < d) (h1 : d < Δ) :
    Sp V (k + 1) h0.le ≃L[ℝ] Sp V k h0.le :=
  SFT.Fredholm.endIso (bas V) k h0.le (SFT.Fredholm.gap_pos h0 h1 hA) hS hs isCutoff_stdCutoff

variable (hS : IsSymm S) (hs : IsLoopSmooth S) (hA : ∀ μ ∈ specSet (SFT.Fredholm.asymOp J₀ S), μ ∉ Ioo (-Δ) 0) (h0 : 0 < d) (h1 : d < Δ)

/-- `∂_s f + J₀ ∂_t f + S(t) f + κ(s) f`. -/
def mfn (J₀ : ComplexStr V) (S : C(S¹, V →L[ℝ] V)) (Δ : ℝ) (f : ℝ × ℝ → V) (p : ℝ × ℝ) : V :=
  fderiv ℝ f p (1, 0) + J₀.J (fderiv ℝ f p (0, 1)) + S (p.2 : S¹) (f p) + kp Δ p.1 • f p

lemma contDiff_val (hk : 3 ≤ k) (u : Sp V k hd) : ContDiff ℝ 1 (val (by omega) u) := by
  rw [show val (by omega) u = _ from funext (val_eq (by omega) u)]
  exact ContDiff.sum fun i _ => (contDiff_evC hk (u i)).smul contDiff_const

lemma fderiv_val (hk : 3 ≤ k) (u : Sp V k hd) (p v : ℝ × ℝ) : fderiv ℝ (val (show 2 ≤ k by omega) u) p v =
    ∑ i, fderiv ℝ (evC (show 2 ≤ k by omega) (u i)) p v • bas V i := by
  have h1 : HasFDerivAt (fun q => ∑ i, evC (show 2 ≤ k by omega) (u i) q • bas V i) (∑ i, (fderiv ℝ (evC (show 2 ≤ k by omega) (u i)) p).smulRight (bas V i)) p :=
    HasFDerivAt.fun_sum fun i _ => ((contDiff_evC hk (u i)).differentiable one_ne_zero p).hasFDerivAt.smul_const _
  rw [show val (show 2 ≤ k by omega) u = _ from funext (val_eq (by omega) u), h1.fderiv]
  simp [sum_apply]

lemma inner_fderiv_val (hk : 3 ≤ k) (u : Sp V k hd) (p v : ℝ × ℝ) (i) :
    ⟪bas V i, fderiv ℝ (val (show 2 ≤ k by omega) u) p v⟫ = fderiv ℝ (evC (show 2 ≤ k by omega) (u i)) p v := by
  classical
  rw [fderiv_val hk, inner_sum, Finset.sum_eq_single i (fun j _ hj => by rw [inner_smul_right, (bas V).inner_eq_zero hj.symm, mul_zero]) (by simp),
    inner_smul_right, (bas V).inner_eq_one, mul_one]

lemma inner_clm (A : V →L[ℝ] V) (v : V) (i) : ⟪bas V i, A v⟫ = ∑ l, ⟪bas V i, A (bas V l)⟫ * ⟪bas V l, v⟫ := by
  conv_lhs => rw [← (bas V).sum_repr' v]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right, mul_comm]

lemma evC_add (hk : 2 ≤ k) (u v : Polyfold.CylinderSobolev.H k hd) (p : ℝ × ℝ) : evC hk (u + v) p = evC hk u p + evC hk v p := map_add (evL hk p) u v

lemma evC_smul (hk : 2 ≤ k) (c : ℝ) (u : Polyfold.CylinderSobolev.H k hd) (p : ℝ × ℝ) : evC hk (c • u) p = c * evC hk u p := map_smul (evL hk p) c u

lemma evC_sum (hk : 2 ≤ k) {ι : Type*} (s : Finset ι) (u : ι → Polyfold.CylinderSobolev.H k hd) (p : ℝ × ℝ) : evC hk (∑ i ∈ s, u i) p = ∑ i ∈ s, evC hk (u i) p :=
  map_sum (evL hk p) u s

lemma evC_mulF (hk : 2 ≤ k) {A : ℝ × ℝ → ℝ} (hA : SFT.Fredholm.IsCoef A) (u : Polyfold.CylinderSobolev.H k hd) (p : ℝ × ℝ) :
    evC hk (SFT.Fredholm.mulF k hd A hA u) p = A p * evC hk u p :=
  congrFun (evC_eq hk _ (hA.smPer.1.continuous.mul (continuous_evC hk u)) (fun s t => congrArg₂ (· * ·) (hA.smPer.2 s t) (evC_per hk u s t))
    ((SFT.Fredholm.val_mulF hA u).trans ((evC_ae hk u).mono fun x hx => congrArg (A x * ·) hx))) p

lemma evC_lowH (hk : 2 ≤ k) (u : Polyfold.CylinderSobolev.H (k + 1) hd) (p : ℝ × ℝ) : evC hk (GWMemoir.NeckNeg.lowH k hd u) p = evC (by omega) u p :=
  congrFun (evC_congr_val hk (by omega) rfl) p

/-- **The values of the model.** -/
theorem val_model (hk : 2 ≤ k) (u : Sp V (k + 1) h0.le) (p : ℝ × ℝ) :
    val hk (model hS hs hA k h0 h1 u) p = mfn J₀ S Δ (val (show 2 ≤ k + 1 by omega) u) p := by
  classical
  have key : ∀ v w : V, (∀ i, ⟪bas V i, v⟫ = ⟪bas V i, w⟫) → v = w := fun v w h => by
    rw [← (bas V).sum_repr' v, ← (bas V).sum_repr' w]; simp only [h]
  refine key _ _ fun i => ?_
  rw [inner_val, model, SFT.Fredholm.endIso_apply, SFT.Fredholm.dOp_apply, SFT.Fredholm.tOp_apply]
  rw [evC_add, evC_sum, (evC_deriv hk (u i) p).1]
  simp only [evC_add, evC_smul, evC_mulF, evC_lowH, (evC_deriv hk _ p).2]
  have e : (∑ l, ⟪bas V i, bas V l⟫ * (kp Δ p.1 * ⟪bas V l, val (show 2 ≤ k + 1 by omega) u p⟫)) = kp Δ p.1 * ⟪bas V i, val (show 2 ≤ k + 1 by omega) u p⟫ := by
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [(bas V).inner_eq_zero hj.symm, zero_mul]) (by simp), (bas V).inner_eq_one, one_mul]
  rw [mfn, inner_add_right, inner_add_right, inner_add_right, inner_smul_right, ← e, inner_clm J₀.J, inner_clm (S (p.2 : S¹)), inner_fderiv_val (by omega),
    add_assoc, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  rw [inner_fderiv_val (by omega), inner_val, SFT.Fredholm.matJ, SFT.Fredholm.matK, SFT.Fredholm.matS, kp]
  rcases eq_or_ne i l with rfl | hil
  · rw [(bas V).inner_eq_one, if_pos rfl]; ring
  · rw [(bas V).inner_eq_zero hil, if_neg hil]; ring

lemma exists_low (hk : 2 ≤ k) {d' : ℝ} (hd'' : 0 ≤ d') (hd' : d ≤ d') (w : Sp V (k + 1) hd'') :
    ∃ w' : Sp V k hd, ∀ p, val hk w' p = val (show 2 ≤ k + 1 by omega) w p :=
  ⟨fun i => inclH hd hd'' (Nat.le_succ k) hd' (w i), fun p => by
    rw [val_eq, val_eq]
    exact Finset.sum_congr rfl fun i _ => congrArg (· • bas V i) (congrFun (evC_congr_val (u := inclH hd hd'' (Nat.le_succ k) hd' (w i)) (v := w i) hk (by omega) (valCLM_inclH hd hd'' (Nat.le_succ k) hd' (w i))) p)⟩

/-- The model does not depend on the level: a solution on one level of a right-hand side in the next level. -/
theorem model_symm_level (hk : 2 ≤ k) {d' : ℝ} (h0' : 0 < d') (h1' : d' < Δ) (hd' : d ≤ d') {f : Sp V k h0.le} {f' : Sp V (k + 1) h0'.le}
    (h : ∀ p, val hk f p = val (by omega) f' p) (p : ℝ × ℝ) :
    val (show 2 ≤ k + 1 by omega) ((model hS hs hA k h0 h1).symm f) p = val (show 2 ≤ k + 1 + 1 by omega) ((model hS hs hA (k + 1) h0' h1').symm f') p := by
  obtain ⟨w, hw⟩ : ∃ w, model hS hs hA (k + 1) h0' h1' w = f' := (model hS hs hA (k + 1) h0' h1').surjective f'
  obtain ⟨w', e1⟩ := exists_low (d := d) (hd := h0.le) (show 2 ≤ k + 1 by omega) h0'.le hd' w
  have e2 : model hS hs hA k h0 h1 w' = f := val_injective hk fun p => by
    rw [val_model, h, ← hw, val_model _ _ _ _ _ (by omega)]
    simp only [mfn, funext e1]
  rw [← e2, ← hw, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply, e1]

end Mdl

end SFT
