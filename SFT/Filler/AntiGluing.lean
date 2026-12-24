import SFT.Filler.NeckData

/-!
# Gluing and anti-gluing at a fixed parameter; anti-gluing with antipodal constants

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §11, §18.3;
Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, (4.15), where the anti-glued map on the infinite cylinder `C_a = ℝ × S¹` has the
constants `κ` and `-κ` at the two ends.

`N : NeckData`, `p ∈ D ∩ C`, `a = a(p) ≠ 0`, `R = φ(|a|)`; the notation is that of `SFT.Filler.NeckData`.

* `antiL a m h = ⊖̂_a h = -(1 - β_a) h^x + β_a h^y ∈ H^{ℓ+m,δ_m}(ℝ × S¹)`; `wedL a m` is a right inverse with `⊕̂_a ∘ wedL a = 0`.
* `N.lam p m h = λ(p, h) ∈ ℝ^κ`; `N.plat p m c = (F(s - R/2) ∑ c_i X_i, F(-s' - R/2) ∑ c_i X_i)`.
* `rhoOp_eq`: `π̂_a h = h - wedL a (⊖̂_a h)`; `projOp_eq`: `π_p h = π̂_a h - plat p (λ(p, h))`.
* **`N.antiEquiv`**: `h ↦ (⊖̂_a h, λ(p, h))` is an isomorphism of `ker π_p` onto `H^{ℓ+m,δ_m}(ℝ × S¹, ℝ^ι) × ℝ^κ`, on every level `m`.  The pair
  represents the map `⊖̂_a h + (1 - 2β_a) κ = -(1 - β_a)(h^x - κ) + β_a (h^y - κ)` on `C_a`, with the limits `κ` and `-κ`.
* `projOp_eq_self_iff`: `π_p h = h` if and only if `⊖̂_a h = 0` and `λ(p, h) = 0`; `projOp_idem`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.Neck SFT.Orbit

noncomputable section

namespace SFT.Filler

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-! ## 1. The hat gluing for vector-valued pairs -/

section Hat

variable {ℓ : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)
  {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ) (m : ℕ)

/-- The level `m` of `H^{ℓ,δ}(ℝ × S¹, ℝ^ι)`. -/
abbrev Cyl (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (ι : Type) (m : ℕ) : Type := ι → H (ℓ + m) (δ_nonneg δ h0 hmono m)

/-- The pair of the restrictions of `u` to `ℝ⁺ × S¹` and of `v` to `ℝ⁻ × S¹`. -/
def pr (u v : Cyl ℓ δ h0 hmono ι m) : (pairSc ℓ δ h0 hmono ι) m := (fun i => qPo ℓ δ h0 hmono m (u i), fun i => qNo ℓ δ h0 hmono m (v i))

lemma exists_pr (x : (pairSc ℓ δ h0 hmono ι) m) : ∃ u v, x = pr m u v := by
  have h1 : ∀ i, ∃ u, qPo ℓ δ h0 hmono m u = x.1 i := fun i => Submodule.mkQ_surjective _ _
  have h2 : ∀ i, ∃ v, qNo ℓ δ h0 hmono m v = x.2 i := fun i => Submodule.mkQ_surjective _ _
  choose u hu using h1
  choose v hv using h2
  exact ⟨u, v, Prod.ext (funext fun i => (hu i).symm) (funext fun i => (hv i).symm)⟩

/-- **`⊖̂_a`** for vector-valued pairs. -/
def antiL : (pairSc ℓ δ h0 hmono ι) m →L[ℝ] Cyl ℓ δ h0 hmono ι m :=
  ContinuousLinearMap.pi fun i => (BPh ℓ δ h0 hmono hβ hR2 m).comp ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)) +
    (BNh ℓ δ h0 hmono hβ hR2 ϑ m).comp ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))

/-- The pair with `⊕̂_a = 0` and `⊖̂_a = w`. -/
def wedL (R ϑ : ℝ) : Cyl ℓ δ h0 hmono ι m →L[ℝ] (pairSc ℓ δ h0 hmono ι) m :=
  (ContinuousLinearMap.pi fun i => -(WPh ℓ δ h0 hmono hβ (R := R) m).comp (ContinuousLinearMap.proj i)).prod
    (ContinuousLinearMap.pi fun i => (WNh ℓ δ h0 hmono hβ (R := R) ϑ m).comp (ContinuousLinearMap.proj i))

lemma antiL_apply (x : (pairSc ℓ δ h0 hmono ι) m) (i : ι) :
    antiL hβ hR2 ϑ m x i = (PhiHat ℓ δ h0 hmono hβ hR2 ϑ m (x.1 i, x.2 i)).2 := rfl

/-- The value on representatives. -/
lemma antiL_pr (u v : Cyl ℓ δ h0 hmono ι m) (i : ι) : antiL hβ hR2 ϑ m (pr m u v) i =
    mulHL _ (m5 hβ R (ℓ + m)) (u i) + mulHL _ (m1 hβ R (ℓ + m)) (shH R ϑ (v i)) := rfl

lemma wedL_apply (w : Cyl ℓ δ h0 hmono ι m) (i : ι) :
    ((wedL hβ m R ϑ w).1 i, (wedL hβ m R ϑ w).2 i) = PsiHat ℓ δ h0 hmono hβ hR2 ϑ m (0, w i) := by
  refine Prod.ext ?_ ?_
  · change -(WPh ℓ δ h0 hmono hβ (R := R) m) (w i) = PPh ℓ δ h0 hmono hβ hR2 m 0 - WPh ℓ δ h0 hmono hβ (R := R) m (w i)
    rw [map_zero, zero_sub]
  · change (WNh ℓ δ h0 hmono hβ (R := R) ϑ m) (w i) = PNh ℓ δ h0 hmono hβ hR2 ϑ m 0 + WNh ℓ δ h0 hmono hβ (R := R) ϑ m (w i)
    rw [map_zero, zero_add]

lemma wedL_eq_pr (w : Cyl ℓ δ h0 hmono ι m) : wedL hβ m R ϑ w = pr m (fun i => mulHL _ (m4 hβ R (ℓ + m)) (-w i))
    (fun i => shH (-R) (-ϑ) (mulHL _ (m3 hβ R (ℓ + m)) (w i))) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => rfl)
  change -qPo ℓ δ h0 hmono m (mulHL _ (m4 hβ R (ℓ + m)) (w i)) = qPo ℓ δ h0 hmono m (mulHL _ (m4 hβ R (ℓ + m)) (-w i))
  rw [map_neg, map_neg]

/-- `⊖̂_a ∘ wedL = id`. -/
theorem antiL_wedL (w : Cyl ℓ δ h0 hmono ι m) : antiL hβ hR2 ϑ m (wedL hβ m R ϑ w) = w := funext fun i => by
  exact (congrArg (fun y => (PhiHat ℓ δ h0 hmono hβ hR2 ϑ m y).2) (wedL_apply hβ hR2 ϑ m w i)).trans
    (congrArg Prod.snd (phiHat_psiHat ℓ δ h0 hmono hβ hR2 ϑ m (0, w i)))

lemma clm_split {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (T : A × B →L[ℝ] C) (y : A × B) : T (y.1, 0) + T (0, y.2) = T y := by
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

lemma piHatOp_eq {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (y : (scFHat ℓ δ h0 hmono) m) : piHatOp ℓ δ h0 hmono hβ a m y =
    y - PsiHat ℓ δ h0 hmono hβ (two_le_glLength ha ha') (glTwist a) m
      (0, (PhiHat ℓ δ h0 hmono hβ (two_le_glLength ha ha') (glTwist a) m y).2) := by
  have e1 : piHatOp ℓ δ h0 hmono hβ a m y = piHatLvl ℓ δ h0 hmono hβ (two_le_glLength ha ha') (glTwist a) m y := by
    change piHatT ℓ δ h0 hmono hβ m a y = _
    unfold piHatT
    rw [dif_pos ⟨ha, ha'⟩]
  exact e1.trans (eq_sub_iff_add_eq.2 ((clm_split (PsiHat ℓ δ h0 hmono hβ (two_le_glLength ha ha') (glTwist a) m) _).trans
    (psiHat_phiHat ℓ δ h0 hmono hβ (two_le_glLength ha ha') (glTwist a) m y)))

/-- `π̂_a h = h - wedL (⊖̂_a h)`. -/
theorem rhoOp_eq {a : ℂ} (ha : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (x : (pairSc ℓ δ h0 hmono ι) m) :
    rhoOp ℓ δ h0 hmono hβ a m x = x - wedL hβ m (glLength a) (glTwist a) (antiL hβ (two_le_glLength ha ha') (glTwist a) m x) := by
  set w := antiL hβ (two_le_glLength ha ha') (glTwist a) m x with hw
  have h1 := fun i => piHatOp_eq (h0 := h0) (hmono := hmono) hβ m ha ha' (x.1 i, x.2 i)
  have h2 := fun i => wedL_apply hβ (two_le_glLength ha ha') (glTwist a) m w i
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have e1 := congrArg Prod.fst (h1 i)
    have e2 := congrArg Prod.fst (h2 i)
    exact e1.trans (congrArg (x.1 i - ·) e2.symm)
  · have e1 := congrArg Prod.snd (h1 i)
    have e2 := congrArg Prod.snd (h2 i)
    exact e1.trans (congrArg (x.2 i - ·) e2.symm)

end Hat

/-! ## 2. Traces of products with a loop -/

section Loops

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- The average of `g(t) φ(s)` on the circle `s = σ`. -/
lemma trH_of_val (hk : 1 ≤ k) (σ : ℝ) {φ : ℝ → ℝ} (hφ : IsTest fun x : ℝ × ℝ => φ x.1) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hp : ∀ t, g (t + 1) = g t) (w : H k hd) (hw : (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] fun y => g y.2 * φ y.1) :
    trH hk σ w = φ σ * ∫ t in Ioc (0 : ℝ) 1, g t := by
  have ht : IsTest fun x : ℝ × ℝ => g x.2 * φ x.1 := by
    refine ⟨(hg.comp contDiff_snd).mul hφ.smooth, fun s t => ?_, ?_⟩
    · simp only [hp]
    · obtain ⟨C, hC⟩ := hφ.bddSupp
      exact ⟨C, fun s t h => by simp only [hC s t h, mul_zero]⟩
  have e : w = toH k hd ht := H_ext (hw.trans (Neck.val_toH (m := k) (hδ := hd) ht).symm)
  rw [e, trH_toH, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun t => by simp only; ring)

variable [DecidableEq κ]

/-- `Y (X (c_j w_j)_j)` for functions `w_j = φ(s)`. -/
lemma trH_mulT_mulT (hk : 2 ≤ k) (σ : ℝ) (Y : LoopMat P κ ι) (X : LoopMat P ι κ) (p : P)
    (hYX : ∀ i j, ∫ t in Ioc (0 : ℝ) 1, ∑ l, Y.B i l (p, t) * X.B l j (p, t) = if i = j then 1 else 0)
    {φ : ℝ → ℝ} (hφ : IsTest fun x : ℝ × ℝ => φ x.1) (w : H k hd) (hw : (H.val w : ℝ × ℝ → ℝ) =ᵐ[cyl] fun y => φ y.1)
    (c : κ → ℝ) (i : κ) : trH (by omega : 1 ≤ k) σ (mulT hk Y p (mulT hk X p fun j => c j • w) i) = φ σ * c i := by
  have hY : ∀ i l, Continuous fun t : ℝ => Y.B i l (p, t) := fun i l => (Y.smooth i l).continuous.comp (Continuous.prodMk_right p)
  have hX : ∀ i l, Continuous fun t : ℝ => X.B i l (p, t) := fun i l => (X.smooth i l).continuous.comp (Continuous.prodMk_right p)
  have h1 : ∀ᵐ y ∂cyl, ∀ l, H.val (mulT hk X p (fun j => c j • w) l) y = ∑ j, X.B l j (p, y.2) * H.val (c j • w) y :=
    ae_all_iff.2 fun l => val_mulT hk X p _ l
  have h2 : ∀ᵐ y ∂cyl, ∀ j, H.val (c j • w) y = c j • H.val w y := ae_all_iff.2 fun j => val_smul_ae _ _
  rw [trH_of_val (by omega) σ hφ (g := fun t => ∑ l, Y.B i l (p, t) * ∑ j, X.B l j (p, t) * c j)]
  · congr 1
    have e : ∀ t, ∑ l, Y.B i l (p, t) * ∑ j, X.B l j (p, t) * c j = ∑ j, (∑ l, Y.B i l (p, t) * X.B l j (p, t)) * c j := fun t => by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [e]
    rw [integral_finsetSum _ fun j _ => ?_]
    · simp only [integral_mul_const, hYX]
      simp
    · exact ((continuous_finsetSum _ fun l _ => (hY i l).mul (hX l j)).mul continuous_const).integrableOn_Ioc
  · exact ContDiff.sum fun l _ => ((Y.smooth i l).comp (contDiff_prodMk_right p)).mul
      (ContDiff.sum fun j _ => ((X.smooth l j).comp (contDiff_prodMk_right p)).mul contDiff_const)
  · intro t; simp only [Y.periodic, X.periodic]
  · filter_upwards [val_mulT hk Y p (mulT hk X p fun j => c j • w) i, h1, h2, hw] with y e1 e2 e3 e4
    rw [e1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [e2 l]
    simp only [e3, e4, smul_eq_mul]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

end Loops

/-! ## 3. The functional `λ` and the asymptotic constants -/

namespace NeckData

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] [DecidableEq κ]
  (N : NeckData P ι κ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- `c ↦ (f(s - R/2) c, f(-s' - R/2) c)`. -/
def stepPair {f : ℝ → ℝ} {c₀ M : ℝ} (hf : IsStep f c₀ M) (ℓ : ℕ) (a : ℂ) (m : ℕ) : (κ → ℝ) →L[ℝ] (pairSc ℓ δ h0 hmono κ) m :=
  (ContinuousLinearMap.pi fun j => (show ℝ →L[ℝ] _ from stepP hf ℓ δ h0 hmono (glLength a / 2) m).comp (ContinuousLinearMap.proj j)).prod
    (ContinuousLinearMap.pi fun j => (show ℝ →L[ℝ] _ from stepN hf ℓ δ h0 hmono (glLength a / 2) m).comp (ContinuousLinearMap.proj j))

/-- **`c ↦ (f(s - R/2) ∑ c_i X_i, f(-s' - R/2) ∑ c_i X_i)`.** -/
def platF {f : ℝ → ℝ} {c₀ M : ℝ} (hf : IsStep f c₀ M) (p : P) (m : ℕ) : (κ → ℝ) →L[ℝ] (pairSc ℓ δ h0 hmono ι) m :=
  (N.xOp hℓ δ h0 hmono p m).comp (stepPair δ h0 hmono hf ℓ (N.a p) m)

/-- **The coefficients of `κ`**: `λ_i(p, h) = ½ [∮ ⟨Y_i, h^x(R/2, ·)⟩ + ∮ ⟨Y_i, h^y(-R/2, ·)⟩]`. -/
def lam (p : P) (m : ℕ) : (pairSc ℓ δ h0 hmono ι) m →L[ℝ] (κ → ℝ) :=
  (ContinuousLinearMap.pi fun j => (1 / 2 : ℝ) •
    ((show _ →L[ℝ] ℝ from avX ℓ δ h0 hmono hℓ (N.a p) m).comp ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ _ _)) +
      (show _ →L[ℝ] ℝ from avY ℓ δ h0 hmono hℓ (N.a p) m).comp ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ _ _)))).comp
    (N.yOp hℓ δ h0 hmono p m)

/-- **The plateau** `c ↦ (F(s - R/2) ∑ c_i X_i, F(-s' - R/2) ∑ c_i X_i)`. -/
abbrev plat (p : P) (m : ℕ) : (κ → ℝ) →L[ℝ] (pairSc ℓ δ h0 hmono ι) m := N.platF hℓ δ h0 hmono (isStep_F3 hβ) p m

lemma lam_apply (p : P) (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) (j : κ) : N.lam hℓ δ h0 hmono p m x j =
    1 / 2 * ((show ℝ from avX ℓ δ h0 hmono hℓ (N.a p) m ((N.yOp hℓ δ h0 hmono p m x).1 j)) +
      (show ℝ from avY ℓ δ h0 hmono hℓ (N.a p) m ((N.yOp hℓ δ h0 hmono p m x).2 j))) := rfl

/-- The rank-one term in terms of `λ`. -/
lemma kapOp_eq {f : ℝ → ℝ} {c₀ M : ℝ} (hf : IsStep f c₀ M) {ℓ' : ℕ} (hℓ' : 2 ≤ ℓ') (p : P) (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) :
    N.kapOp hℓ δ h0 hmono hf hℓ' p m x = N.platF hℓ' δ h0 hmono hf p m ((2 : ℝ) • N.lam hℓ δ h0 hmono p m x) := by
  refine congrArg (N.xOp hℓ' δ h0 hmono p m) ?_
  set y := N.yOp hℓ δ h0 hmono p m x with hy
  have e : ∀ j, ((2 : ℝ) • N.lam hℓ δ h0 hmono p m x) j = (show ℝ from avX ℓ δ h0 hmono hℓ (N.a p) m (y.1 j)) +
      (show ℝ from avY ℓ δ h0 hmono hℓ (N.a p) m (y.2 j)) := fun j => by
    rw [Pi.smul_apply, lam_apply, smul_eq_mul]; ring
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · change stepP hf ℓ' δ h0 hmono (glLength (N.a p) / 2) m (avX ℓ δ h0 hmono hℓ (N.a p) m (y.1 j)) +
      stepP hf ℓ' δ h0 hmono (glLength (N.a p) / 2) m (avY ℓ δ h0 hmono hℓ (N.a p) m (y.2 j)) =
        stepP hf ℓ' δ h0 hmono (glLength (N.a p) / 2) m (((2 : ℝ) • N.lam hℓ δ h0 hmono p m x) j)
    rw [e j]; exact (map_add _ _ _).symm
  · change stepN hf ℓ' δ h0 hmono (glLength (N.a p) / 2) m (avY ℓ δ h0 hmono hℓ (N.a p) m (y.2 j)) +
      stepN hf ℓ' δ h0 hmono (glLength (N.a p) / 2) m (avX ℓ δ h0 hmono hℓ (N.a p) m (y.1 j)) =
        stepN hf ℓ' δ h0 hmono (glLength (N.a p) / 2) m (((2 : ℝ) • N.lam hℓ δ h0 hmono p m x) j)
    rw [e j]; exact (map_add _ _ _).symm.trans (congrArg _ (add_comm _ _))

/-- **`π_p h = π̂_a h - plat p (λ(p, h))`.** -/
theorem projOp_eq (p : P) (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) : N.projOp hℓ δ h0 hmono hβ p m x =
    rhoOp ℓ δ h0 hmono hβ (N.a p) m x - N.plat hℓ δ h0 hmono hβ p m (N.lam hℓ δ h0 hmono p m x) := by
  change _ + (-(1 / 2) : ℝ) • N.kapOp hℓ δ h0 hmono (isStep_F3 hβ) hℓ p m x = _
  rw [kapOp_eq, map_smul, smul_smul, sub_eq_add_neg]
  congr 1
  rw [show (-(1 / 2) : ℝ) * 2 = -1 by norm_num, neg_one_smul]

variable {δ h0 hmono}

lemma xOp_pr (p : P) (m : ℕ) (u v : Cyl ℓ δ h0 hmono κ m) : N.xOp hℓ δ h0 hmono p m (pr m u v) =
    pr m (mulT (by omega) N.Xx p u) (mulT (by omega) N.Xy p v) :=
  Prod.ext (LoopMat.op_π N.Xx p (modP ℓ δ h0 hmono) (two_le_P δ h0 hmono hℓ) m u)
    (LoopMat.op_π N.Xy p (modN ℓ δ h0 hmono) (two_le_N δ h0 hmono hℓ) m v)

lemma yOp_pr (p : P) (m : ℕ) (u v : Cyl ℓ δ h0 hmono ι m) : N.yOp hℓ δ h0 hmono p m (pr m u v) =
    pr m (mulT (by omega) N.Yx p u) (mulT (by omega) N.Yy p v) :=
  Prod.ext (LoopMat.op_π N.Yx p (modP ℓ δ h0 hmono) (two_le_P δ h0 hmono hℓ) m u)
    (LoopMat.op_π N.Yy p (modN ℓ δ h0 hmono) (two_le_N δ h0 hmono hℓ) m v)

lemma platF_eq_pr {f : ℝ → ℝ} {c₀ M : ℝ} (hf : IsStep f c₀ M) (p : P) (m : ℕ) (c : κ → ℝ) :
    N.platF hℓ δ h0 hmono hf p m c = pr m
      (mulT (by omega) N.Xx p fun j => c j • stepVec hf (ℓ + m) (δ_nonneg δ h0 hmono m) (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (glLength (N.a p) / 2))
      (mulT (by omega) N.Xy p fun j => c j • stepVec hf (ℓ + m) (δ_nonneg δ h0 hmono m) (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) (glLength (N.a p) / 2)) :=
  N.xOp_pr hℓ p m _ _

section Fixed

variable {p : P} (hp : p ∈ N.D ∩ N.C) (ha : N.a p ≠ 0)

include hp in
lemma lt_half : ‖N.a p‖ < 1 / 2 := (N.small p hp.1).trans (by norm_num)

include hp ha in
lemma two_le_R : 2 ≤ glLength (N.a p) := two_le_glLength ha (N.lt_half hp)

include hp ha in
/-- `λ` on representatives: the average on the middle circle of `½ Y (u + v(· - R, · - ϑ))`. -/
lemma lam_pr (m : ℕ) (u v : Cyl ℓ δ h0 hmono ι m) (j : κ) : N.lam hℓ δ h0 hmono p m (pr m u v) j =
    1 / 2 * (trH (by omega) (glLength (N.a p) / 2) (mulT (by omega) N.Yx p u j) +
      trH (by omega) (glLength (N.a p) / 2) (mulT (by omega) N.Yx p (fun i => shH (glLength (N.a p)) (glTwist (N.a p)) (v i)) j)) := by
  rw [lam_apply, yOp_pr]
  have e1 := avX_mk (h0 := h0) (hmono := hmono) (hℓ := hℓ) ha (N.lt_half hp) m (mulT (by omega : 2 ≤ ℓ + m) N.Yx p u j)
  have e2 := avY_mk (h0 := h0) (hmono := hmono) (hℓ := hℓ) ha (N.lt_half hp) m (mulT (by omega : 2 ≤ ℓ + m) N.Yy p v j)
  have e3 := congrFun (mulT_shH (hδ := δ_nonneg δ h0 hmono m) (by omega : 2 ≤ ℓ + m) N.Yx p (N.match_Y p hp ha) (glLength (N.a p)) v) j
  rw [e3, trH_shH, show glLength (N.a p) / 2 - glLength (N.a p) = -(glLength (N.a p) / 2) by ring]
  exact congrArg (1 / 2 * ·) (congrArg₂ (· + ·) e1 e2)

include hp ha in
/-- `λ ∘ wedL = 0`. -/
theorem lam_wedL (m : ℕ) (w : Cyl ℓ δ h0 hmono ι m) :
    N.lam hℓ δ h0 hmono p m (wedL hβ m (glLength (N.a p)) (glTwist (N.a p)) w) = 0 := funext fun j => by
  rw [wedL_eq_pr, lam_pr N hℓ hp ha]
  simp only [shH_shH']
  rw [mulT_mulHL (by omega : 2 ≤ ℓ + m) N.Yx p (m4 hβ (glLength (N.a p)) (ℓ + m)) (fun i => -w i),
    mulT_mulHL (by omega : 2 ≤ ℓ + m) N.Yx p (m3 hβ (glLength (N.a p)) (ℓ + m)) w, trH_mulHL, trH_mulHL, βa_half hβ]
  have e : mulT (by omega : 2 ≤ ℓ + m) N.Yx p (fun i => -w i) = -mulT (by omega : 2 ≤ ℓ + m) N.Yx p w := by
    have := mulT_smul (by omega : 2 ≤ ℓ + m) N.Yx p (-1) w
    rw [neg_one_smul, neg_one_smul] at this
    exact this
  rw [e, Pi.neg_apply, map_neg, F3_half, show F4 (1 / 2) = 1 by norm_num [F4]]
  simp

/-- The vector `f(s - R/2)` on `ℝ⁺ × S¹`. -/
abbrev sP {f : ℝ → ℝ} {c₀ M : ℝ} (hf : IsStep f c₀ M) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (ℓ m : ℕ) (R : ℝ) :
    H (ℓ + m) (δ_nonneg δ h0 hmono m) := stepVec hf (ℓ + m) (δ_nonneg δ h0 hmono m) (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (R / 2)

/-- The vector `f(-s' - R/2)` on `ℝ⁻ × S¹`. -/
abbrev sN {f : ℝ → ℝ} {c₀ M : ℝ} (hf : IsStep f c₀ M) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (ℓ m : ℕ) (R : ℝ) :
    H (ℓ + m) (δ_nonneg δ h0 hmono m) := stepVec hf (ℓ + m) (δ_nonneg δ h0 hmono m) (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) (R / 2)

include hβ in
lemma val_m5_sP {f : ℝ → ℝ} {c₀ M R : ℝ} (hf : IsStep f c₀ M) (hR2 : 2 ≤ R) (m : ℕ) :
    (H.val (mulHL _ (m5 hβ R (ℓ + m)) (sP hf δ h0 hmono ℓ m R)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun y => (β (y.1 - R / 2) - 1) * f (y.1 - R / 2) := by
  have h1 : (H.val (mulHL _ (m5 hβ R (ℓ + m)) (sP hf δ h0 hmono ℓ m R)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _ := val_mulHL _ (m5 hβ R (ℓ + m)) _
  filter_upwards [h1, val_stepVec (n := ℓ + m) (hd := δ_nonneg δ h0 hmono m) hf (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (R / 2)]
    with y e1 e2
  rw [e1]
  by_cases hs : 0 < y.1
  · rw [show valCLM _ _ (sP hf δ h0 hmono ℓ m R) y = _ from e2 (by simpa using hs), one_mul]; rfl
  · rw [show βa β R y.1 = 1 from hβ.one_of_le _ (by linarith), show β (y.1 - R / 2) = 1 from hβ.one_of_le _ (by linarith)]
    simp

include hβ in
lemma val_m1_sN {f : ℝ → ℝ} {c₀ M R : ℝ} (hf : IsStep f c₀ M) (hR2 : 2 ≤ R) (ϑ : ℝ) (m : ℕ) :
    (H.val (mulHL _ (m1 hβ R (ℓ + m)) (shH R ϑ (sN hf δ h0 hmono ℓ m R))) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun y => β (y.1 - R / 2) * f (-(y.1 - R / 2)) := by
  have h1 : (H.val (mulHL _ (m1 hβ R (ℓ + m)) (shH R ϑ (sN hf δ h0 hmono ℓ m R))) : ℝ × ℝ → ℝ) =ᵐ[cyl] _ :=
    val_mulHL _ (m1 hβ R (ℓ + m)) _
  have hq := (measurePreserving_shT R ϑ).quasiMeasurePreserving
  filter_upwards [h1, val_shH R ϑ (sN hf δ h0 hmono ℓ m R), hq.ae (val_stepVec (n := ℓ + m) (hd := δ_nonneg δ h0 hmono m) hf
    (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) (R / 2))] with y e1 e2 e3
  rw [e1, e2]
  by_cases hs : y.1 < R
  · rw [e3 (by simp only [Neck.shT]; linarith)]
    simp only [Neck.shT]
    rw [show -1 * (y.1 - R) - R / 2 = -(y.1 - R / 2) by ring]; rfl
  · rw [show βa β R y.1 = 0 from hβ.zero_of_ge (by linarith), show β (y.1 - R / 2) = 0 from hβ.zero_of_ge (by linarith)]
    simp

include hp ha in
/-- `⊖̂_a` of a pair of multiples of `X`. -/
lemma antiL_pr_X (m : ℕ) (c : κ → ℝ) (u v : H (ℓ + m) (δ_nonneg δ h0 hmono m)) (i : ι) :
    antiL hβ (N.two_le_R hp ha) (glTwist (N.a p)) m (pr (h0 := h0) (hmono := hmono) m
      (mulT (by omega) N.Xx p fun j => c j • u) (mulT (by omega) N.Xy p fun j => c j • v)) i =
      mulT (by omega) N.Xx p (fun j => c j • (mulHL _ (m5 hβ (glLength (N.a p)) (ℓ + m)) u +
        mulHL _ (m1 hβ (glLength (N.a p)) (ℓ + m)) (shH (glLength (N.a p)) (glTwist (N.a p)) v))) i := by
  have hk : 2 ≤ ℓ + m := by omega
  have e1 := congrFun (mulT_shH hk N.Xx p (N.match_X p hp ha) (glLength (N.a p)) fun j => c j • v) i
  have e2 := congrFun (mulT_mulHL hk N.Xx p (m5 hβ (glLength (N.a p)) (ℓ + m)) fun j => c j • u) i
  have e3 := congrFun (mulT_mulHL hk N.Xx p (m1 hβ (glLength (N.a p)) (ℓ + m))
    fun j => shH (glLength (N.a p)) (glTwist (N.a p)) (c j • v)) i
  rw [antiL_pr, ← e1, ← e2, ← e3, ← Pi.add_apply, ← mulT_add]
  refine congrFun (congrArg (mulT hk N.Xx p) (funext fun j => ?_)) i
  rw [Pi.add_apply, map_smul, map_smul, map_smul, smul_add]

include hp ha in
/-- **`⊖̂_a ∘ plat = 0`.** -/
theorem antiL_plat (m : ℕ) (c : κ → ℝ) :
    antiL hβ (N.two_le_R hp ha) (glTwist (N.a p)) m (N.plat hℓ δ h0 hmono hβ p m c) = 0 := funext fun i => by
  have e : mulHL _ (m5 hβ (glLength (N.a p)) (ℓ + m)) (sP (isStep_F3 hβ) δ h0 hmono ℓ m (glLength (N.a p))) +
      mulHL _ (m1 hβ (glLength (N.a p)) (ℓ + m)) (shH (glLength (N.a p)) (glTwist (N.a p))
        (sN (isStep_F3 hβ) δ h0 hmono ℓ m (glLength (N.a p)))) = 0 := H_ext (by
    filter_upwards [val_add_ae (mulHL _ (m5 hβ (glLength (N.a p)) (ℓ + m)) (sP (isStep_F3 hβ) δ h0 hmono ℓ m (glLength (N.a p))))
      (mulHL _ (m1 hβ (glLength (N.a p)) (ℓ + m)) (shH (glLength (N.a p)) (glTwist (N.a p))
        (sN (isStep_F3 hβ) δ h0 hmono ℓ m (glLength (N.a p))))),
      val_m5_sP (h0 := h0) (hmono := hmono) (ℓ := ℓ) hβ (isStep_F3 hβ) (N.two_le_R hp ha) m,
      val_m1_sN (h0 := h0) (hmono := hmono) (ℓ := ℓ) hβ (isStep_F3 hβ) (N.two_le_R hp ha) (glTwist (N.a p)) m,
      (val_zero_ae : (H.val (0 : H (ℓ + m) (δ_nonneg δ h0 hmono m)) : ℝ × ℝ → ℝ) =ᵐ[cyl] _)] with y e1 e2 e3 e4
    rw [e1, e2, e3, e4, ← beta_symm hβ]
    set b := β (y.1 - glLength (N.a p) / 2)
    change (b - 1) * F3 b + b * F3 (1 - b) = 0
    rw [F3, F3, show (1 - b) ^ 2 + (1 - (1 - b)) ^ 2 = b ^ 2 + (1 - b) ^ 2 by ring]
    ring)
  rw [platF_eq_pr, antiL_pr_X N hℓ hβ hp ha, e]
  simp only [smul_zero]
  have := mulT_smul (hδ := δ_nonneg δ h0 hmono m) (by omega : 2 ≤ ℓ + m) N.Xx p 0 0
  rw [zero_smul, zero_smul] at this
  exact congrFun this i

lemma isTest_sub {φ : ℝ → ℝ} (h : IsTest fun x : ℝ × ℝ => φ x.1) (R : ℝ) : IsTest fun x : ℝ × ℝ => φ (x.1 - R) := by
  refine ⟨h.smooth.comp (contDiff_fst.sub contDiff_const |>.prodMk contDiff_snd), fun s t => rfl, ?_⟩
  obtain ⟨C, hC⟩ := h.bddSupp
  refine ⟨C + |R|, fun s t hs => hC (s - R) t ?_⟩
  have := abs_sub_abs_le_abs_sub s R
  linarith

include hp ha in
/-- **`λ ∘ plat = id`.** -/
theorem lam_plat (m : ℕ) (c : κ → ℝ) : N.lam hℓ δ h0 hmono p m (N.plat hℓ δ h0 hmono hβ p m c) = c := funext fun j => by
  set R := glLength (N.a p) with hR
  have hR2 : 2 ≤ R := N.two_le_R hp ha
  have hk : 2 ≤ ℓ + m := by omega
  have hF : F3 (β 0) = 1 := by
    have := hβ.symm 0
    rw [neg_zero] at this
    rw [show β 0 = 1 / 2 by linarith, F3_half]
  have t1 := isTest_step (isStep_F3 hβ) (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) (R / 2)
  have t2 := isTest_step (isStep_F3 hβ) (Or.inr rfl : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1) (R / 2)
  have t2' := isTest_sub (φ := fun s => trCut (-1 * s) * F3 (β (-1 * s - R / 2))) t2 R
  rw [platF_eq_pr, lam_pr N hℓ hp ha]
  have e1 := trH_mulT_mulT hk (R / 2) N.Yx N.Xx p (N.dual p hp ha)
    (φ := fun s => trCut (1 * s) * F3 (β (1 * s - R / 2))) t1 (sP (isStep_F3 hβ) δ h0 hmono ℓ m R)
    (Neck.val_toH (m := ℓ + m) (hδ := δ_nonneg δ h0 hmono m) t1) c j
  have e2 := congrFun (congrArg (mulT hk N.Yx p) (mulT_shH hk N.Xx p (N.match_X p hp ha) R
    fun j => c j • sN (isStep_F3 hβ) δ h0 hmono ℓ m R)) j
  have hv : (H.val (shH R (glTwist (N.a p)) (sN (isStep_F3 hβ) δ h0 hmono ℓ m R)) : ℝ × ℝ → ℝ) =ᵐ[cyl]
      fun y => trCut (-1 * (y.1 - R)) * F3 (β (-1 * (y.1 - R) - R / 2)) := by
    have hq := (measurePreserving_shT R (glTwist (N.a p))).quasiMeasurePreserving
    filter_upwards [val_shH R (glTwist (N.a p)) (sN (isStep_F3 hβ) δ h0 hmono ℓ m R),
      hq.ae (Neck.val_toH (m := ℓ + m) (hδ := δ_nonneg δ h0 hmono m) t2)] with y e1 e2
    exact e1.trans e2
  have e3 := trH_mulT_mulT hk (R / 2) N.Yx N.Xx p (N.dual p hp ha)
    (φ := fun s => trCut (-1 * (s - R)) * F3 (β (-1 * (s - R) - R / 2))) t2' (shH R (glTwist (N.a p)) (sN (isStep_F3 hβ) δ h0 hmono ℓ m R)) hv c j
  simp only [map_smul] at e2
  rw [e1, ← e2, e3, Glue249.trCut_eq_one (by linarith), Glue249.trCut_eq_one (by linarith), show 1 * (R / 2) - R / 2 = 0 by ring,
    show -1 * (R / 2 - R) - R / 2 = 0 by ring, hF]
  ring

/-! ## 4. The projection and the coordinates of its kernel -/

include hp ha in
/-- `⊖̂_a (π_p h) = 0`. -/
theorem antiL_projOp (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) :
    antiL hβ (N.two_le_R hp ha) (glTwist (N.a p)) m (N.projOp hℓ δ h0 hmono hβ p m x) = 0 := by
  rw [projOp_eq, rhoOp_eq hβ m ha (N.lt_half hp), map_sub, map_sub, antiL_wedL, N.antiL_plat hℓ hβ hp ha, sub_self, sub_zero]

include hp ha in
/-- `λ(p, π_p h) = 0`. -/
theorem lam_projOp (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) :
    N.lam hℓ δ h0 hmono p m (N.projOp hℓ δ h0 hmono hβ p m x) = 0 := by
  rw [projOp_eq, rhoOp_eq hβ m ha (N.lt_half hp), map_sub, map_sub, N.lam_wedL hℓ hβ hp ha, N.lam_plat hℓ hβ hp ha, sub_zero, sub_self]

include hp ha in
/-- **The points of the retract**: `π_p h = h` if and only if `⊖̂_a h = 0` and `κ = 0`, i.e. if the anti-glued map with antipodal
constants vanishes. -/
theorem projOp_eq_self_iff (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) : N.projOp hℓ δ h0 hmono hβ p m x = x ↔
    antiL hβ (N.two_le_R hp ha) (glTwist (N.a p)) m x = 0 ∧ N.lam hℓ δ h0 hmono p m x = 0 := by
  constructor
  · intro h
    exact ⟨h ▸ N.antiL_projOp hℓ hβ hp ha m x, h ▸ N.lam_projOp hℓ hβ hp ha m x⟩
  · rintro ⟨h1, h2⟩
    rw [projOp_eq, rhoOp_eq hβ m ha (N.lt_half hp), h1, h2, map_zero, map_zero, sub_zero, sub_zero]

/-- **The coordinates of the fibre**: `(u, c) ↦ wedL u + plat c`. -/
def ofAnti (hβ : IsCutoff β) (p : P) (m : ℕ) (y : Cyl ℓ δ h0 hmono ι m × (κ → ℝ)) : (pairSc ℓ δ h0 hmono ι) m :=
  wedL hβ m (glLength (N.a p)) (glTwist (N.a p)) y.1 + N.plat hℓ δ h0 hmono hβ p m y.2

include hp ha in
lemma antiL_ofAnti (m : ℕ) (y : Cyl ℓ δ h0 hmono ι m × (κ → ℝ)) :
    antiL hβ (N.two_le_R hp ha) (glTwist (N.a p)) m (N.ofAnti hℓ hβ p m y) = y.1 := by
  rw [ofAnti, map_add, antiL_wedL, N.antiL_plat hℓ hβ hp ha, add_zero]

include hp ha in
lemma lam_ofAnti (m : ℕ) (y : Cyl ℓ δ h0 hmono ι m × (κ → ℝ)) : N.lam hℓ δ h0 hmono p m (N.ofAnti hℓ hβ p m y) = y.2 := by
  rw [ofAnti, map_add, N.lam_wedL hℓ hβ hp ha, N.lam_plat hℓ hβ hp ha, zero_add]

include hp ha in
/-- `h = π_p h + ofAnti (⊖̂_a h, λ(p, h))`. -/
lemma projOp_add_ofAnti (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) : N.projOp hℓ δ h0 hmono hβ p m x +
    N.ofAnti hℓ hβ p m (antiL hβ (N.two_le_R hp ha) (glTwist (N.a p)) m x, N.lam hℓ δ h0 hmono p m x) = x := by
  rw [projOp_eq, rhoOp_eq hβ m ha (N.lt_half hp), ofAnti]; abel

/-- **The anti-gluing with antipodal constants is a coordinate of `ker π_p`**: on every level `m`,
`h ↦ (⊖̂_a h, λ(p, h))` is an isomorphism of `ker π_p` onto `H^{ℓ+m,δ_m}(ℝ × S¹, ℝ^ι) × ℝ^κ`. -/
def antiEquiv (m : ℕ) : LinearMap.ker (N.projOp hℓ δ h0 hmono hβ p m).toLinearMap ≃ₗ[ℝ]
    (Cyl ℓ δ h0 hmono ι m × (κ → ℝ)) :=
  LinearEquiv.ofBijective (((antiL hβ (N.two_le_R hp ha) (glTwist (N.a p)) m).prod (N.lam hℓ δ h0 hmono p m)).toLinearMap.comp
    (Submodule.subtype _)) (by
      constructor
      · rintro ⟨x, hx⟩ ⟨y, hy⟩ h
        have hx' : N.projOp hℓ δ h0 hmono hβ p m x = 0 := hx
        have hy' : N.projOp hℓ δ h0 hmono hβ p m y = 0 := hy
        have h' : (antiL hβ (N.two_le_R hp ha) (glTwist (N.a p)) m x, N.lam hℓ δ h0 hmono p m x) =
          (antiL hβ (N.two_le_R hp ha) (glTwist (N.a p)) m y, N.lam hℓ δ h0 hmono p m y) := h
        refine Subtype.ext ?_
        change x = y
        rw [← N.projOp_add_ofAnti hℓ hβ hp ha m x, ← N.projOp_add_ofAnti hℓ hβ hp ha m y, hx', hy', h']
      · intro y
        refine ⟨⟨N.ofAnti hℓ hβ p m y, ?_⟩, Prod.ext (N.antiL_ofAnti hℓ hβ hp ha m y) (N.lam_ofAnti hℓ hβ hp ha m y)⟩
        have h := N.projOp_add_ofAnti hℓ hβ hp ha m (N.ofAnti hℓ hβ p m y)
        rw [N.antiL_ofAnti hℓ hβ hp ha, N.lam_ofAnti hℓ hβ hp ha] at h
        exact add_eq_right.1 h)

end Fixed

/-- `π_p ∘ π_p = π_p`, for every `p ∈ D ∩ C`. -/
theorem projOp_idem {p : P} (hp : p ∈ N.D ∩ N.C) (m : ℕ) (x : (pairSc ℓ δ h0 hmono ι) m) :
    N.projOp hℓ δ h0 hmono hβ p m (N.projOp hℓ δ h0 hmono hβ p m x) = N.projOp hℓ δ h0 hmono hβ p m x := by
  by_cases ha : N.a p = 0
  · rw [N.projOp_of_zero hℓ hβ ha]
  · exact (N.projOp_eq_self_iff hℓ hβ hp ha m _).2 ⟨N.antiL_projOp hℓ hβ hp ha m x, N.lam_projOp hℓ hβ hp ha m x⟩

end NeckData

end SFT.Filler
