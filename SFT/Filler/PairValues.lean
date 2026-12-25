import SFT.Filler.NeckReading
import SFT.Filler.NeckCoefficients
import SFT.Filler.GluedLinearization
import SFT.Fredholm.FrameTransfer
import SFT.Building.NodeCoretraction

/-!
# The values of the linear filled operators

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, (2.4), (2.5), §4.3–§4.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11.

The pairs `(h^x, h^y)` are represented by the functions `f true (s, t) = h^x(s, t)`, `f false (s, t) = h^y(-s, -t)`, `s > 0` (`IsRep`).

* `ae_glueZ`, `cv_antiL`, `lam_rep`: the gluing `⊕_a`, the anti-gluing `⊖_a` and the constants `λ` in terms of these functions.
* `cv_cylOp`: the values of the operator of the filler on the infinite cylinder.
* **`gluR_linGlued`**, **`antR_linGlued`**: for `a(v) ≠ 0` the values of `⊕̂_a (𝓛'_v k)` and of `⊖̂_a (𝓛'_v k)`.
* **`linPairAt_rep`**: the values of the linearization at the two half-cylinders, for `a(v) = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.General GWMemoir.Neck
open SFT.Orbit (vecE SobModel CRData Matching DerivPair)

noncomputable section

namespace SFT.Filler

variable {ι κ : Type} [Fintype ι] [Fintype κ] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-! ## 1. Tuples on the infinite cylinder -/

section Cyl

variable {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k)

lemma cv_ae (u : Option ι → H k hd) : ∀ᵐ y ∂cyl, vecE ι (fun o => H.val (u o) y) = cv hk u y := by
  filter_upwards [ae_all_iff.2 fun o => evC_ae hk (u o)] with y e
  exact congrArg (vecE ι) (funext e)

lemma continuous_cv (u : Option ι → H k hd) : Continuous (cv hk u) := (cylClass_cv hk u).cont

lemma cv_per (u : Option ι → H k hd) (s t : ℝ) : cv hk u (s, t + 1) = cv hk u (s, t) := (cylClass_cv hk u).per s t

lemma cv_eq (u : Option ι → H k hd) {g : ℝ × ℝ → SFT.Orbit.Tgt ι} (hg : Continuous g) (hp : ∀ s t, g (s, t + 1) = g (s, t))
    (h : ∀ᵐ y ∂cyl, vecE ι (fun o => H.val (u o) y) = g y) : cv hk u = g := by
  have h1 : ∀ o, evC hk (u o) = fun y => (vecE ι).symm (g y) o := fun o =>
    evC_eq hk _ ((continuous_apply o).comp ((vecE ι).symm.continuous.comp hg)) (fun s t => by rw [hp]) (by
      filter_upwards [h] with y e
      rw [← e, ContinuousLinearEquiv.symm_apply_apply])
  funext y
  simp only [cv, h1]
  exact (vecE ι).apply_symm_apply (g y)

/-- Translations and rotations. -/
lemma evC_shH (R ϑ : ℝ) (u : H k hd) (y : ℝ × ℝ) : evC hk (shH R ϑ u) y = evC hk u (y - (R, ϑ)) := by
  refine congrFun (evC_eq hk _ (g := fun y => evC hk u (y - (R, ϑ))) ((continuous_evC hk u).comp (continuous_id.sub continuous_const)) (fun s t => ?_) ?_) y
  · have := evC_per hk u (s - R) (t - ϑ)
    rw [show ((s, t + 1) : ℝ × ℝ) - (R, ϑ) = (s - R, t - ϑ + 1) from Prod.ext rfl (by simp only [Prod.snd_sub]; ring), this]; rfl
  · filter_upwards [val_shH R ϑ u, (measurePreserving_shT R ϑ).quasiMeasurePreserving.ae (evC_ae hk u)] with y e1 e2
    refine e1.trans (e2.trans ?_)
    obtain ⟨n, hn⟩ := rot_int ϑ y.2
    simp only [Neck.shT]; rw [hn, evC_perInt]; rfl

/-- Multiplications with loops. -/
lemma evC_mulT {κ' : Type} [Fintype κ'] (B : LoopMat P κ' κ) (p : P) (u : κ → H k hd) (i : κ') (y : ℝ × ℝ) : evC hk (mulT hk B p u i) y = B.app p y.2 (fun j => evC hk (u j) y) i := by
  refine congrFun (evC_eq hk _ (g := fun y => B.app p y.2 (fun j => evC hk (u j) y) i) ?_ (fun s t => ?_) ?_) y
  · exact continuous_finsetSum _ fun j _ => ((B.smooth i j).continuous.comp (by fun_prop)).mul (continuous_evC hk _)
  · simp only [LoopMat.app, B.periodic, evC_per]
  · filter_upwards [val_mulT hk B p u i, ae_all_iff.2 fun j => evC_ae hk (u j)] with y e1 e2
    rw [e1]; exact Finset.sum_congr rfl fun j _ => by rw [e2 j]

/-- Multiplications with functions of `s`. -/
lemma evC_mulHL (χ : ℝ → ℝ) (h : Mult k χ) (u : H k hd) (y : ℝ × ℝ) : evC hk (mulHL χ h u) y = χ y.1 * evC hk u y := by
  refine congrFun (evC_eq hk _ (g := fun y => χ y.1 * evC hk u y) ((h.smooth.continuous.comp continuous_fst).mul (continuous_evC hk u)) (fun s t => by simp only [evC_per]) ?_) y
  filter_upwards [val_mulHL χ h u, evC_ae hk u] with y e1 e2
  exact e1.trans (congrArg (χ y.1 * ·) e2)

lemma evC_add' (u v : H k hd) (y : ℝ × ℝ) : evC hk (u + v) y = evC hk u y + evC hk v y := by
  refine congrFun (evC_eq hk _ (g := fun y => evC hk u y + evC hk v y) ((continuous_evC hk u).add (continuous_evC hk v)) (fun s t => by simp only [evC_per]) ?_) y
  filter_upwards [val_add_ae u v, evC_ae hk u, evC_ae hk v] with y e1 e2 e3
  rw [e1, e2, e3]

lemma evC_smul' (r : ℝ) (u : H k hd) (y : ℝ × ℝ) : evC hk (r • u) y = r * evC hk u y := by
  refine congrFun (evC_eq hk _ (g := fun y => r * evC hk u y) (continuous_const.mul (continuous_evC hk u)) (fun s t => by simp only [evC_per]) ?_) y
  filter_upwards [val_smul_ae r u, evC_ae hk u] with y e1 e2
  rw [e1, e2]; rfl

/-- The action of a matrix of loops on `ℝ × ℝ^ι`. -/
def act (A : LoopMat P (Option ι) (Option ι)) (p : P) (t : ℝ) (z : SFT.Orbit.Tgt ι) : SFT.Orbit.Tgt ι := vecE ι (A.app p t ((vecE ι).symm z))

lemma differentiable_cv (hk3 : 3 ≤ k) (u : Option ι → H k hd) : Differentiable ℝ (cv hk u) :=
  ((cylClass_cv hk u).contDiff_one hk3).differentiable (by simp)

lemma fderiv_cv (hk3 : 3 ≤ k) (u : Option ι → H k hd) (y v : ℝ × ℝ) : fderiv ℝ (cv hk u) y v = vecE ι fun o => fderiv ℝ (evC hk (u o)) y v := by
  have h1 : ∀ o, HasFDerivAt (evC hk (u o)) (fderiv ℝ (evC hk (u o)) y) y := fun o =>
    (((cylClass_evC hk (u o)).contDiff_one hk3).differentiable (by simp) y).hasFDerivAt
  have h2 := ((vecE ι : (Option ι → ℝ) →L[ℝ] SFT.Orbit.Tgt ι).hasFDerivAt.comp y (hasFDerivAt_pi.2 h1)).fderiv
  exact congrArg (fun L => L v) h2

lemma evC_bump {β : ℝ → ℝ} (hβ : IsCutoff β) (e : ℝ) (y : ℝ × ℝ) : evC hk (bump hβ e k hd) y = deriv β (y.1 - e) := by
  have h1 : Continuous fun y : ℝ × ℝ => deriv β (y.1 - e) := (hβ.smooth.continuous_deriv (by simp)).comp (by fun_prop)
  exact congrFun (evC_eq hk _ (g := fun y => deriv β (y.1 - e)) h1 (fun s t => rfl) (GWMemoir.val_toH (isTest_deriv hβ e))) y

end Cyl

section CylOp

variable {d : ℝ} {hd : 0 ≤ d} {ℓ m : ℕ} (hℓ : 2 ≤ ℓ)

/-- **The values of `∂_s u + J ∂_t u + S u`.** -/
theorem vecE_DT (J S : LoopMat P (Option ι) (Option ι)) (p : P) (u : Option ι → H (ℓ + 1 + m) hd) (y : ℝ × ℝ) :
    cv (by omega : 2 ≤ ℓ + m) (DT hℓ m J S p u) y = fderiv ℝ (cv (by omega : 2 ≤ ℓ + 1 + m) u) y (1, 0) + act J p y.2 (fderiv ℝ (cv (by omega : 2 ≤ ℓ + 1 + m) u) y (0, 1)) +
      act S p y.2 (cv (by omega : 2 ≤ ℓ + 1 + m) u y) := by
  have hk0 : 2 ≤ ℓ + m := by omega
  have hk1 : 2 ≤ ℓ + 1 + m := by omega
  have hi : ∀ o, evC (by omega : 2 ≤ ℓ + m + 1) (inclH hd hd (by omega : ℓ + m + 1 ≤ ℓ + 1 + m) le_rfl (u o)) = evC hk1 (u o) := fun o => evC_congr_val _ _ rfl
  have hi0 : ∀ o, evC hk0 (inC ℓ m hd (u o)) = evC hk1 (u o) := fun o => evC_congr_val _ _ rfl
  have e1 : ∀ o, evC hk0 (dsC ℓ m hd (u o)) y = fderiv ℝ (evC hk1 (u o)) y (1, 0) := fun o => by rw [← hi]; exact (evC_deriv hk0 _ y).1
  have e2 : ∀ o, evC hk0 (dtC ℓ m hd (u o)) y = fderiv ℝ (evC hk1 (u o)) y (0, 1) := fun o => by rw [← hi]; exact (evC_deriv hk0 _ y).2
  rw [fderiv_cv hk1 (by omega), fderiv_cv hk1 (by omega), act, act, cv, cv, ← map_add, ← map_add, ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
  refine congrArg _ (funext fun i => ?_)
  rw [DT, evC_add', evC_add', evC_mulT, evC_mulT, e1]
  simp only [e2, hi0, Pi.add_apply]
  ring

/-- **The values of the operator of the filler** on the infinite cylinder. -/
theorem cv_cylOp [DecidableEq κ] (N : NeckData P (Option ι) κ) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β) (e : ℝ) (p : P)
    (u : Cyl (ℓ + 1) δ h0 hmono (Option ι) m) (c : κ → ℝ) (y : ℝ × ℝ) :
    cv (by omega : 2 ≤ ℓ + m) (N.cylOp hℓ δ h0 hmono hβ e p m (u, c)) y = fderiv ℝ (cv (by omega : 2 ≤ ℓ + 1 + m) u) y (1, 0) +
      act N.Jx p y.2 (fderiv ℝ (cv (by omega : 2 ≤ ℓ + 1 + m) u) y (0, 1)) + act N.Sx p y.2 (cv (by omega : 2 ≤ ℓ + 1 + m) u y) -
        (2 * deriv β (y.1 - e)) • ∑ j, c j • colV N.Xx j (p, y.2) := by
  have hk0 : 2 ≤ ℓ + m := by omega
  rw [← vecE_DT hℓ, sub_eq_add_neg, ← neg_smul]
  have e2 : ((-(2 * deriv β (y.1 - e))) • ∑ j, c j • colV N.Xx j (p, y.2) : SFT.Orbit.Tgt ι) =
      vecE ι fun i => -(N.Xx.app p y.2 (fun j => 2 * c j * deriv β (y.1 - e)) i) := by
    simp only [colV, ← map_smul, ← map_sum]
    refine congrArg _ (funext fun i => ?_)
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, LoopMat.app, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e2, cv, cv, ← map_add]
  refine congrArg _ (funext fun i => ?_)
  have e3 : N.cylOp hℓ δ h0 hmono hβ e p m (u, c) i = DT hℓ m N.Jx N.Sx p u i + (-1 : ℝ) • mulT hk0 N.Xx p (fun j => (2 * c j) • bump hβ e (ℓ + m) (δ_nonneg δ h0 hmono m)) i := by
    rw [neg_one_smul, ← sub_eq_add_neg]; rfl
  rw [e3, evC_add', evC_smul', evC_mulT, neg_one_mul]
  simp only [evC_smul', evC_bump]
  rfl

end CylOp

/-! ## 2. Gluing and anti-gluing of representatives -/

section Glue

variable {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {m : ℕ} (hk : 2 ≤ ℓ + m) {β : ℝ → ℝ} (hβ : IsCutoff β) {R ϑ : ℝ} (hR : 2 ≤ R)
  {x : (pairSc ℓ δ h0 hmono (Option ι)) m} {f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι}

/-- **The anti-glued function** `(β(s - R/2) - 1) f_x(s, t) + β(s - R/2) f_y(R - s, ϑ - t)`. -/
def antR (β : ℝ → ℝ) (f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι) (R ϑ : ℝ) (y : ℝ × ℝ) : SFT.Orbit.Tgt ι := (β (y.1 - R / 2) - 1) • f true y + β (y.1 - R / 2) • f false ((R, ϑ) - y)

include hR in
lemma cv_antiL (h : IsRep hk x f) (y : ℝ × ℝ) : cv hk (antiL hβ hR ϑ m x) y = antR β f R ϑ y := by
  obtain ⟨u, v, rfl, h1⟩ := h.ex
  have e1 : cv hk (antiL hβ hR ϑ m (pr m u v)) y = (β (y.1 - R / 2) - 1) • cv hk u y + β (y.1 - R / 2) • cv hk v (y - (R, ϑ)) := by
    simp only [cv, ← map_smul, ← map_add]
    refine congrArg _ (funext fun o => ?_)
    rw [antiL_pr, evC_add', evC_mulHL, evC_mulHL, evC_shH]; rfl
  rw [e1, antR]
  congr 1
  · rcases le_or_gt y.1 0 with hy | hy
    · rw [hβ.one_of_le _ (by linarith), sub_self, zero_smul, zero_smul]
    · rw [(h1 y hy).1]
  · rcases le_or_gt R y.1 with hy | hy
    · rw [hβ.zero_of_ge (by linarith), zero_smul, zero_smul]
    · rw [(h1 ((R, ϑ) - y) (by simpa using hy)).2, neg_sub]

/-- **The values of `⊕_a`** are those of the glued representatives. -/
lemma ae_glueZ (h : IsRep hk x f) : ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 R →
    (SFT.Orbit.modZ ℓ δ h0 hmono R).vfn (SFT.Orbit.glueZ ℓ δ h0 hmono hβ R ϑ m x) y = gluR β f R ϑ true y := by
  obtain ⟨u, v, rfl, h1⟩ := h.ex
  have a1 : ∀ᵐ y ∂cyl, y.1 ∈ Ioi (0 : ℝ) → (SFT.Orbit.modP ℓ δ h0 hmono).vfn (m := m) (pr m u v).1 y = cv hk u y := by
    filter_upwards [ae_all_iff.2 fun o => (SFT.Orbit.modP ℓ δ h0 hmono).fn_π (m := m) (u o), cv_ae hk u] with y e1 e2 hy
    exact (congrArg (vecE ι) (funext fun o => e1 o hy)).trans e2
  have a2 : ∀ᵐ y ∂cyl, y.1 ∈ Iio (0 : ℝ) → (SFT.Orbit.modN ℓ δ h0 hmono).vfn (m := m) (pr m u v).2 y = cv hk v y := by
    filter_upwards [ae_all_iff.2 fun o => (SFT.Orbit.modN ℓ δ h0 hmono).fn_π (m := m) (v o), cv_ae hk v] with y e1 e2 hy
    exact (congrArg (vecE ι) (funext fun o => e1 o hy)).trans e2
  filter_upwards [SFT.Orbit.vfn_glueZ hβ R ϑ (pr m u v), a1, (measurePreserving_shT R ϑ).quasiMeasurePreserving.ae a2] with y e1 e2 e3 hy
  have e4 : cv hk v (Neck.shT R ϑ y) = cv hk v (y - (R, ϑ)) := by
    obtain ⟨n, hn⟩ := rot_int ϑ y.2
    refine congrArg (vecE ι) (funext fun o => ?_)
    simp only [Neck.shT]; rw [hn, evC_perInt]; rfl
  rw [e1 hy, e2 hy.1, e3 (by change y.1 - R < 0; linarith [hy.2]), e4, gluR, (h1 y hy.1).1]
  change _ = _ + _ • f false _
  rw [(h1 ((R, ϑ) - y) (by simpa using hy.2)).2, neg_sub]

end Glue

/-- **The constants `λ`** in terms of the glued representatives: `λ_j = ∫ ⟨Y_j(t), (⊕_a x)(R/2, t)⟩ dt`. -/
theorem lam_rep [DecidableEq κ] (N : NeckData P (Option ι) κ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {m : ℕ} (hk : 2 ≤ ℓ + m) {β : ℝ → ℝ} (hβ : IsCutoff β)
    {p : P} (hp : p ∈ N.D ∩ N.C) (ha : N.a p ≠ 0) {x : (pairSc ℓ δ h0 hmono (Option ι)) m} {f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (h : IsRep hk x f) (j : κ) :
    N.lam hℓ δ h0 hmono p m x j =
      ∫ t in Ioc (0 : ℝ) 1, N.Yx.app p t ((vecE ι).symm (gluR β f (glLength (N.a p)) (glTwist (N.a p)) true (glLength (N.a p) / 2, t))) j := by
  obtain ⟨u, v, rfl, h1⟩ := h.ex
  have hR := N.two_le_R hp ha
  set R := glLength (N.a p)
  set ϑ := glTwist (N.a p)
  have key : ∀ w : H (ℓ + m) (δ_nonneg δ h0 hmono m), trH (by omega) (R / 2) w = ∫ t in Ioc (0 : ℝ) 1, evC hk w (R / 2, t) := fun w => by
    rw [SFT.trH_eq_integral (h0 := h0) (hmono := hmono) hℓ, intervalIntegral.integral_of_le zero_le_one]; rfl
  have hc : ∀ w : H (ℓ + m) (δ_nonneg δ h0 hmono m), IntegrableOn (fun t => evC hk w (R / 2, t)) (Ioc (0 : ℝ) 1) := fun w =>
    (((continuous_evC hk w).comp (continuous_const.prodMk continuous_id)).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [N.lam_pr hℓ hp ha, key, key, ← integral_add (hc _) (hc _), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have h2 : β (R / 2 - R / 2) = 1 / 2 := by have := hβ.symm 0; rw [neg_zero] at this; rw [sub_self]; linarith
  have e1 : (vecE ι).symm (gluR β f R ϑ true (R / 2, t)) = fun o => 1 / 2 * (evC hk (u o) (R / 2, t) + evC hk (shH R ϑ (v o)) (R / 2, t)) := by
    rw [gluR, (h1 _ (by change 0 < R / 2; linarith)).1]
    change (vecE ι).symm (_ + _ • f false _) = _
    rw [(h1 _ (by change 0 < R - R / 2; linarith)).2, neg_sub]
    simp only [h2, cv, ← map_smul, ← map_add, ContinuousLinearEquiv.symm_apply_apply]
    funext o
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, evC_shH]
    ring
  simp only [evC_mulT, e1, LoopMat.app]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun o _ => by ring

/-! ## 3. The values of the operators -/

section Values

variable {I : Set ℝ} {E F : ScBanach} {M : SobModel I E} {K : SobModel I F}

/-- **The linearization of the Cauchy–Riemann operator on a half-cylinder** for differentiable representatives. -/
theorem vfn_fderiv_crLvl_rep (D : CRData P ι) (h : DerivPair M K) {m : ℕ} (p : P) (k k' : Option ι → E m) {G G' : ℝ × ℝ → SFT.Orbit.Tgt ι} (hG : Differentiable ℝ G) (hG' : Differentiable ℝ G')
    (e : ∀ᵐ y ∂cyl, y.1 ∈ I → M.vfn k y = G y) (e' : ∀ᵐ y ∂cyl, y.1 ∈ I → M.vfn k' y = G' y) :
    ∀ᵐ y ∂cyl, y.1 ∈ I → K.vfn (fderiv ℝ (D.crLvl h m) (p, k) (0, k')) y = SFT.Orbit.linAt (fun z => D.J (p, z)) (D.cylMap 0 0 p + G) G' y := by
  have key : ∀ {k : Option ι → E m} {G : ℝ × ℝ → SFT.Orbit.Tgt ι}, Differentiable ℝ G → (∀ᵐ y ∂cyl, y.1 ∈ I → M.vfn k y = G y) → ∀ᵐ y ∂cyl, y.1 ∈ I →
      K.vfn (fun o => h.ds m (k o)) y = fderiv ℝ G y (1, 0) ∧ K.vfn (fun o => h.dt m (k o)) y = fderiv ℝ G y (0, 1) := by
    intro k G hG e
    have hc : ∀ o, Differentiable ℝ fun y => (vecE ι).symm (G y) o := fun o => (differentiable_pi.1 ((vecE ι).symm.differentiable.comp hG)) o
    have h1 : ∀ᵐ y ∂cyl, ∀ o, y.1 ∈ I → HasFDerivAt (fun y => (vecE ι).symm (G y) o)
        (K.fn (h.ds m (k o)) y • ContinuousLinearMap.fst ℝ ℝ ℝ + K.fn (h.dt m (k o)) y • ContinuousLinearMap.snd ℝ ℝ ℝ) y :=
      ae_all_iff.2 fun o => h.hasFDerivAt_rep (k o) (hc o).continuous.continuousOn (e.mono fun y e hy => by
        have := congrArg (fun v => (vecE ι).symm v o) (e hy)
        simpa only [SobModel.vfn, ContinuousLinearEquiv.symm_apply_apply] using this)
    filter_upwards [h1] with y e1 hy
    have h2 : HasFDerivAt G ((vecE ι : (Option ι → ℝ) →L[ℝ] SFT.Orbit.Tgt ι).comp (ContinuousLinearMap.pi fun o =>
        K.fn (h.ds m (k o)) y • ContinuousLinearMap.fst ℝ ℝ ℝ + K.fn (h.dt m (k o)) y • ContinuousLinearMap.snd ℝ ℝ ℝ)) y := by
      have h3 := (vecE ι).hasFDerivAt.comp y (hasFDerivAt_pi.2 fun o => e1 o hy)
      have h4 : (⇑(vecE ι) ∘ fun y o => (vecE ι).symm (G y) o) = G := funext fun y => (vecE ι).apply_symm_apply (G y)
      rwa [h4] at h3
    rw [h2.fderiv]
    constructor
    · refine congrArg (vecE ι) (funext fun o => ?_); simp
    · refine congrArg (vecE ι) (funext fun o => ?_); simp
  filter_upwards [D.vfn_fderiv_crLvl h p 0 k k', e, e', key hG e, key hG' e'] with y a1 a2 a3 a4 a5 hy
  rw [a1 hy, a2 hy, a3 hy, (a4 hy).2, (a5 hy).1, (a5 hy).2, SFT.Orbit.linAt, (D.fderiv_cylMap_add 0 0 p (hG y)).2]
  have e1 : ((0 : P), (0 : ℝ)) = 0 := rfl
  have e2 : fderiv ℝ (fun z => D.J (p, z)) ((D.cylMap 0 0 p + G) y).2 (G' y).2 = fderiv ℝ D.J (p, D.q (p, y.2) + (G y).2) (0, (G' y).2) := by
    have h1 := (D.smooth_J.differentiable (by simp) (p, D.q (p, y.2) + (G y).2)).hasFDerivAt.comp (D.q (p, y.2) + (G y).2) (hasFDerivAt_prodMk_right p _)
    exact congrArg (fun L => L (G' y).2) h1.fderiv
  rw [e2]
  simp only [CRData.linExpr, e1, map_zero, zero_add, Prod.mk_zero_zero, sub_zero, map_add]
  change (1 / 2 : ℝ) • (_ + D.J (p, D.q (p, y.2) + (G y).2) _ + _ + _ + _) = (1 / 2 : ℝ) • (_ + D.J (p, D.q (p, y.2) + (G y).2) _ + _)
  simp only [add_zero]
  congr 1; abel

lemma fderiv_per {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : ℝ × ℝ → V} (hp : ∀ s t, G (s, t + 1) = G (s, t)) (s t : ℝ) (v : ℝ × ℝ) : fderiv ℝ G (s, t + 1) v = fderiv ℝ G (s, t) v := by
  have h1 : (fun y => G (y + (0, 1))) = G := funext fun y => by rw [show y + (0, 1) = (y.1, y.2 + 1) from Prod.ext (add_zero _) rfl, hp]
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := G) (x := (s, t)) (0, 1)
  rw [h1] at h2
  rw [h2]; congr 2; simp

lemma continuous_linAt (D : CRData P ι) (p : P) {G G' : ℝ × ℝ → SFT.Orbit.Tgt ι} (hG : ContDiff ℝ 1 G) (hG' : ContDiff ℝ 1 G') :
    Continuous (SFT.Orbit.linAt (fun z => D.J (p, z)) (D.cylMap 0 0 p + G) G') := by
  have hq : ContDiff ℝ 1 (D.cylMap 0 0 p) := ((contDiff_const.mul contDiff_fst).add contDiff_const).prodMk
    ((D.smooth_q.of_le (by exact_mod_cast le_top)).comp (contDiff_const.prodMk contDiff_snd))
  have hw := hq.add hG
  have hJ : ContDiff ℝ ∞ fun z => D.J (p, z) := D.smooth_J.comp (contDiff_const.prodMk contDiff_id)
  have d : ∀ {H : ℝ × ℝ → SFT.Orbit.Tgt ι}, ContDiff ℝ 1 H → ∀ v, Continuous fun y => fderiv ℝ H y v := fun h v => (h.continuous_fderiv (by simp)).clm_apply continuous_const
  have h2 : Continuous fun y => ((D.cylMap 0 0 p + G) y).2 := continuous_snd.comp hw.continuous
  refine Continuous.smul (continuous_const (y := (1 / 2 : ℝ))) ?_
  exact ((d hG' _).add ((hJ.continuous.comp h2).clm_apply (d hG' _))).add
    ((((hJ.continuous_fderiv (by simp)).comp h2).clm_apply (continuous_snd.comp hG'.continuous)).clm_apply (d hw _))

lemma linAt_per (D : CRData P ι) (p : P) {G G' : ℝ × ℝ → SFT.Orbit.Tgt ι} (hG : ∀ s t, G (s, t + 1) = G (s, t)) (hG' : ∀ s t, G' (s, t + 1) = G' (s, t)) (s t : ℝ) :
    SFT.Orbit.linAt (fun z => D.J (p, z)) (D.cylMap 0 0 p + G) G' (s, t + 1) = SFT.Orbit.linAt (fun z => D.J (p, z)) (D.cylMap 0 0 p + G) G' (s, t) := by
  have hw : ∀ s t, (D.cylMap 0 0 p + G) (s, t + 1) = (D.cylMap 0 0 p + G) (s, t) := fun s t => by
    simp only [Pi.add_apply, hG, CRData.cylMap]
    rw [show D.q (p, t + 1) = D.q (p, t) from D.periodic p t]
  simp only [SFT.Orbit.linAt, fderiv_per hG', fderiv_per hw, hw, hG']

/-- Equality almost everywhere on `J × S¹` for continuous periodic functions. -/
lemma eqOn_of_ae' {f g : ℝ × ℝ → SFT.Orbit.Tgt ι} {J : Set ℝ} (hJ : IsOpen J) (hf : Continuous f) (hg : Continuous g) (pf : ∀ s t, f (s, t + 1) = f (s, t)) (pg : ∀ s t, g (s, t + 1) = g (s, t))
    (h : ∀ᵐ y ∂cyl, y.1 ∈ J → f y = g y) {y : ℝ × ℝ} (hy : y.1 ∈ J) : f y = g y := by
  refine (vecE ι).symm.injective (funext fun o => ?_)
  have c : ∀ {f : ℝ × ℝ → SFT.Orbit.Tgt ι}, Continuous f → Continuous fun y => (vecE ι).symm (f y) o := fun h => (continuous_apply o).comp ((vecE ι).symm.continuous.comp h)
  exact eqOn_of_ae (f := fun y => (vecE ι).symm (f y) o) (g := fun y => (vecE ι).symm (g y) o) hJ (c hf) (c hg) (fun s t => by simp only [pf]) (fun s t => by simp only [pg])
    (h.mono fun y e hy => by simp only [e hy]) hy

lemma cls_one {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {m : ℕ} {hk : 2 ≤ ℓ + m} {x : (pairSc ℓ δ h0 hmono (Option ι)) m} {f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (h : IsRep hk x f)
    (h2 : 3 ≤ ℓ + m) (b : Bool) : ContDiff ℝ 1 (f b) :=
  (h.cls b).contDiff_one h2

section Pair

variable [DecidableEq κ] {N : NeckData P (Option ι) κ} {Dx Dy : CRData P ι} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} {h0 : 0 < δ 0} {hmono : StrictMono δ}
  {β : ℝ → ℝ} (hβ : IsCutoff β) {m : ℕ} {k : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m} {f₀ f g : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι}

/-- **The linearization of the pair of operators** at a smooth pair `w`. -/
theorem linPairAt_rep {w : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hw : ∀ m, w ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)) (p : P)
    (h₀ : IsRep (by omega : 2 ≤ ℓ + 1 + m) (hw m).choose f₀) (h : IsRep (by omega : 2 ≤ ℓ + 1 + m) k f)
    (hg : IsRep (by omega : 2 ≤ ℓ + m) (linPairAt Dx Dy hℓ δ h0 hmono p hw m k) g) {y : ℝ × ℝ} (hy : 0 < y.1) :
    g true y = SFT.Orbit.linAt (fun z => Dx.J (p, z)) (Dx.cylMap 0 0 p + f₀ true) (f true) y ∧
      g false y = SFT.Orbit.linAt (fun z => Dy.J (p, z)) (Dy.cylMap 0 0 p + fun y => f₀ false (-y)) (fun y => f false (-y)) (-y) := by
  have hk0 : 2 ≤ ℓ + m := by omega
  have hk1 : 2 ≤ ℓ + 1 + m := by omega
  have hdiff := (contDiff_crPair Dx Dy hℓ δ h0 hmono m).differentiable (by simp) (p, (hw m).choose)
  have c0 := cls_one h₀ (by omega)
  have c1 := cls_one h (by omega)
  have per : ∀ {k : ℕ} {d : ℝ} {F : ℝ × ℝ → SFT.Orbit.Tgt ι}, CylClass k d F → ∀ s t, F (-(s, t + 1)) = F (-(s, t)) := fun {k d F} h s t => by
    have := h.per (-s) (-t - 1)
    rw [sub_add_cancel] at this
    rw [show -(s, t + 1) = (-s, -t - 1) from Prod.ext rfl (by simp only [Prod.snd_neg]; ring)]
    exact this.symm
  have cn : ∀ {F : ℝ × ℝ → SFT.Orbit.Tgt ι}, ContDiff ℝ 1 F → ContDiff ℝ 1 fun y => F (-y) := fun h => h.comp contDiff_neg
  -- the values of a representative
  have rp : ∀ {ℓ : ℕ} (hk : 2 ≤ ℓ + m) {x : (pairSc ℓ δ h0.le hmono (Option ι)) m} {f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι}, IsRep hk x f →
      (∀ᵐ y ∂cyl, y.1 ∈ Ioi (0 : ℝ) → (SFT.Orbit.modP ℓ δ h0.le hmono).vfn (m := m) x.1 y = f true y) ∧
        ∀ᵐ y ∂cyl, y.1 ∈ Iio (0 : ℝ) → (SFT.Orbit.modN ℓ δ h0.le hmono).vfn (m := m) x.2 y = f false (-y) := by
    rintro ℓ hk x f ⟨-, u, v, rfl, h1⟩
    constructor
    · filter_upwards [ae_all_iff.2 fun o => (SFT.Orbit.modP ℓ δ h0.le hmono).fn_π (m := m) (u o), cv_ae hk u] with y e1 e2 hy
      exact ((congrArg (vecE ι) (funext fun o => e1 o hy)).trans e2).trans (h1 y hy).1.symm
    · filter_upwards [ae_all_iff.2 fun o => (SFT.Orbit.modN ℓ δ h0.le hmono).fn_π (m := m) (v o), cv_ae hk v] with y e1 e2 hy
      refine ((congrArg (vecE ι) (funext fun o => e1 o hy)).trans e2).trans ?_
      rw [(h1 (-y) (neg_pos.2 hy)).2, neg_neg]
  constructor
  · have a := vfn_fderiv_crLvl_rep Dx (SFT.Orbit.dpP hℓ δ h0.le hmono) p (hw m).choose.1 k.1 ((c0 true).differentiable (by simp)) ((c1 true).differentiable (by simp)) (rp hk1 h₀).1 (rp hk1 h).1
    have e1 : (linPairAt Dx Dy hℓ δ h0 hmono p hw m k).1 = fderiv ℝ (Dx.crLvl (SFT.Orbit.dpP hℓ δ h0.le hmono) m) (p, (hw m).choose.1) (0, k.1) := by
      have h2 := ((Dx.contDiff_crLvl (SFT.Orbit.dpP hℓ δ h0.le hmono) m).differentiable (by simp) (p, (hw m).choose.1)).hasFDerivAt.comp (p, (hw m).choose)
        (((ContinuousLinearMap.fst ℝ P _).prod ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ P ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m)))).hasFDerivAt (x := (p, (hw m).choose)))
      exact congrArg (fun L => L (0, k)) (hdiff.hasFDerivAt.fst.unique h2)
    refine eqOn_of_ae' isOpen_Ioi (hg.cls true).cont (continuous_linAt Dx p (c0 true) (c1 true)) (hg.cls true).per (linAt_per Dx p (h₀.cls true).per (h.cls true).per) ?_ hy
    filter_upwards [a, (rp hk0 hg).1] with y e2 e3 hy
    rw [← e3 hy, ← e2 hy, e1]
  · have a := vfn_fderiv_crLvl_rep Dy (SFT.Orbit.dpN hℓ δ h0.le hmono) p (hw m).choose.2 k.2 ((cn (c0 false)).differentiable (by simp)) ((cn (c1 false)).differentiable (by simp)) (rp hk1 h₀).2 (rp hk1 h).2
    have e1 : (linPairAt Dx Dy hℓ δ h0 hmono p hw m k).2 = fderiv ℝ (Dy.crLvl (SFT.Orbit.dpN hℓ δ h0.le hmono) m) (p, (hw m).choose.2) (0, k.2) := by
      have h2 := ((Dy.contDiff_crLvl (SFT.Orbit.dpN hℓ δ h0.le hmono) m).differentiable (by simp) (p, (hw m).choose.2)).hasFDerivAt.comp (p, (hw m).choose)
        (((ContinuousLinearMap.fst ℝ P _).prod ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ P ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m)))).hasFDerivAt (x := (p, (hw m).choose)))
      exact congrArg (fun L => L (0, k)) (hdiff.hasFDerivAt.snd.unique h2)
    have b := eqOn_of_ae' (f := fun y => g false (-y)) (J := Iio 0) isOpen_Iio ((hg.cls false).cont.comp continuous_neg) (continuous_linAt Dy p (cn (c0 false)) (cn (c1 false))) (per (hg.cls false))
      (linAt_per Dy p (per (h₀.cls false)) (per (h.cls false))) (by
        filter_upwards [a, (rp hk0 hg).2] with y e2 e3 hy
        rw [← e3 hy, ← e2 hy, e1]) (y := -y) (neg_neg_of_pos hy)
    simpa only [neg_neg] using b

variable {h₀' : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) 0} (hh : ∀ m, h₀' ∈ range ((pairSc (ℓ + 1) δ h0.le hmono (Option ι)).toBase m)) {T : ℝ} (hN : IsCRNeck N Dx Dy T) {v : P} (hv : v ∈ N.D ∩ N.C) (ha : N.a v ≠ 0)
  (h₀ : IsRep (by omega : 2 ≤ ℓ + 1 + m) (hh m).choose f₀) (h : IsRep (by omega : 2 ≤ ℓ + 1 + m) k f) (hg : IsRep (by omega : 2 ≤ ℓ + m) (linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m k) g)

include hβ in
lemma contDiff_gluR {f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hf : ∀ b, ContDiff ℝ 1 (f b)) (R ϑ : ℝ) (b : Bool) : ContDiff ℝ 1 (gluR β f R ϑ b) := by
  have h1 : ContDiff ℝ 1 fun y : ℝ × ℝ => β (y.1 - R / 2) := (hβ.smooth.of_le (by exact_mod_cast le_top)).comp (by fun_prop)
  exact (h1.smul (hf b)).add ((contDiff_const.sub h1).smul ((hf !b).comp (by fun_prop)))

lemma gluR_per {f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι} (hf : ∀ b s t, f b (s, t + 1) = f b (s, t)) (R ϑ : ℝ) (b : Bool) (s t : ℝ) : gluR β f R ϑ b (s, t + 1) = gluR β f R ϑ b (s, t) := by
  have := hf (!b) (R - s) (ϑ - t - 1)
  rw [sub_add_cancel] at this
  simp only [gluR, hf, Prod.mk_sub_mk]
  rw [this, sub_sub]

include hN hv ha h₀ h hg in
/-- **The glued values of `𝓛'_v k`**, for `a(v) ≠ 0`: the linearization at the glued map. -/
theorem gluR_linGlued {y : ℝ × ℝ} (hy : y.1 ∈ Ioo 0 (glLength (N.a v))) : gluR β g (glLength (N.a v)) (glTwist (N.a v)) true y =
    SFT.Orbit.linAt (fun z => Dx.J (v, z)) (Dx.cylMap 0 0 v + gluR β f₀ (glLength (N.a v)) (glTwist (N.a v)) true) (gluR β f (glLength (N.a v)) (glTwist (N.a v)) true) y := by
  have hR := N.two_le_R hv ha
  have hk1 : 2 ≤ ℓ + 1 + m := by omega
  have hk0 : 2 ≤ ℓ + m := by omega
  have c0 := contDiff_gluR hβ (cls_one h₀ (by omega)) (glLength (N.a v)) (glTwist (N.a v)) true
  have c1 := contDiff_gluR hβ (cls_one h (by omega)) (glLength (N.a v)) (glTwist (N.a v)) true
  have cg : Continuous (gluR β g (glLength (N.a v)) (glTwist (N.a v)) true) := by
    have h1 : Continuous fun y : ℝ × ℝ => β (y.1 - glLength (N.a v) / 2) := hβ.smooth.continuous.comp (by fun_prop)
    exact (h1.smul (hg.cls true).cont).add ((continuous_const.sub h1).smul ((hg.cls false).cont.comp (by fun_prop)))
  refine eqOn_of_ae' isOpen_Ioo cg (continuous_linAt Dx v c0 c1) (gluR_per (fun b => (hg.cls b).per) _ _ _) (linAt_per Dx v (gluR_per (fun b => (h₀.cls b).per) _ _ _) (gluR_per (fun b => (h.cls b).per) _ _ _)) ?_ hy
  have k1 := glueZ_linGlued hℓ δ h0 hmono hβ hh hN hv ha 0 k c0.continuous.continuousOn c1.continuous.continuousOn (ae_glueZ hk1 hβ h₀) (ae_glueZ hk1 hβ h)
  filter_upwards [k1, ae_glueZ hk0 hβ (R := glLength (N.a v)) (ϑ := glTwist (N.a v)) hg] with y e1 e2 hy
  rw [← e2 hy, e1 hy]
  have e3 : ∀ y, fderiv ℝ (Dx.cylMap T 0 v + gluR β f₀ (glLength (N.a v)) (glTwist (N.a v)) true) y (0, 1) =
      fderiv ℝ (Dx.cylMap 0 0 v + gluR β f₀ (glLength (N.a v)) (glTwist (N.a v)) true) y (0, 1) := fun y => by
    rw [(Dx.fderiv_cylMap_add _ _ _ (c0.differentiable (by simp) y)).2, (Dx.fderiv_cylMap_add _ _ _ (c0.differentiable (by simp) y)).2]
  rw [SFT.Orbit.linAt, SFT.Orbit.linAt, e3]; rfl

/-- The constants `λ(v, k)` in terms of the representatives. -/
def lamR (N : NeckData P (Option ι) κ) (β : ℝ → ℝ) (v : P) (f : Bool → ℝ × ℝ → SFT.Orbit.Tgt ι) (j : κ) : ℝ :=
  ∫ t in Ioc (0 : ℝ) 1, N.Yx.app v t ((vecE ι).symm (gluR β f (glLength (N.a v)) (glTwist (N.a v)) true (glLength (N.a v) / 2, t))) j

include hv ha h hg in
/-- **The anti-glued values of `𝓛'_v k`**, for `a(v) ≠ 0`: the operator of the filler. -/
theorem antR_linGlued (y : ℝ × ℝ) : antR β g (glLength (N.a v)) (glTwist (N.a v)) y =
    fderiv ℝ (antR β f (glLength (N.a v)) (glTwist (N.a v))) y (1, 0) + act N.Jx v y.2 (fderiv ℝ (antR β f (glLength (N.a v)) (glTwist (N.a v))) y (0, 1)) +
      act N.Sx v y.2 (antR β f (glLength (N.a v)) (glTwist (N.a v)) y) - (2 * deriv β (y.1 - glLength (N.a v) / 2)) • ∑ j, lamR N β v f j • colV N.Xx j (v, y.2) := by
  have hR := N.two_le_R hv ha
  have hk1 : 2 ≤ ℓ + 1 + m := by omega
  have hk0 : 2 ≤ ℓ + m := by omega
  have e1 : antiL hβ hR (glTwist (N.a v)) m (linGlued N Dx Dy hℓ δ h0 hmono hβ hh v m k) = N.cylOp hℓ δ h0.le hmono hβ (glLength (N.a v) / 2) v m
      (antiL hβ hR (glTwist (N.a v)) m k, N.lam (ℓ := ℓ + 1) (by omega) δ h0.le hmono v m k) := by
    rw [linGlued_apply, map_add, rhoOp_eq hβ m ha (N.lt_half hv), map_sub, antiL_wedL, sub_self, zero_add, N.fillOp_eq hℓ hβ hv ha, antiL_wedL]
  have e2 : cv hk1 (antiL hβ hR (glTwist (N.a v)) m k) = antR β f (glLength (N.a v)) (glTwist (N.a v)) := funext fun y => cv_antiL hk1 hβ hR h y
  rw [← cv_antiL hk0 hβ hR hg, e1, cv_cylOp hℓ, e2]
  simp only [lam_rep N (by omega : 2 ≤ ℓ + 1) hk1 hβ hv ha h, lamR]

end Pair

end Values

end SFT.Filler
