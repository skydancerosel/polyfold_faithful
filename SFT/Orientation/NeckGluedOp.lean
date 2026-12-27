import SFT.Orientation.NeckWindow
import SFT.Orientation.NeckGlueNear
import SFT.Orientation.ConstExample

/-!
# The operator of a glued surface on the surface before the gluing

Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4 and §4.3–4.5; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §10.1 and §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.

`X'` is a surface with necks, obtained from `X`, `D'` is the operator on `X'`, `N_S` the operator on the cylinders, and `T`, `T'` are the total gluing maps of the sections and of the forms. The operator `T'⁻¹ (D' ⊕ N_S) T` on `X` is the operator of `X` outside the necks. In the necks it is the operator of the model with a term of order zero, which is small if the coefficients of `D'` are near `S(t)`.

* `model_intertwines`: on the cylinder the total gluing maps take `D_S + N_R` to `D_S ⊕ N_S`.
* `NeckSurf.midV`: the operator of the model with a term `G` of order zero, in the coordinates of the middle of a neck.
* **`NeckSurf.glued_eq`**: `(D' ⊕ N_S) T x = T' ζ`, if `ζ` is `D x` outside the middle of the necks and has the values `midV` there.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General GWMemoir.Neck Polyfold.CylinderSobolev SFT.Fredholm

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

/-! ## 1. The model -/

section Model

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J : ComplexStr V} {S : SmLoop V} [FiniteDimensional ℝ (kerLoops J S.1)]
  {k : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} {ρ θ : ℝ → ℝ} (h : NeckMatrix ρ θ) (lam : Mdl.Sp V (k + 1) hδ →L[ℝ] kerLoops J S.1)

variable (J S k hδ) in
/-- `∂_s + J ∂_t + S(t)`. -/
def cylS : Mdl.Sp V (k + 1) hδ →L[ℝ] Mdl.Sp V k hδ := dOp k hδ (matJ (Mdl.bas V) J) (matS (Mdl.bas V) S.1) (isCoef_matS S.2.2)

/-- The coefficients of two trivial cylinders give those of the trivial cylinder. -/
theorem glZ_triv (R : ℝ) : glZ (matS (Mdl.bas V) S.1) (matS (Mdl.bas V) S.1) (matS (Mdl.bas V) S.1) R = matS (Mdl.bas V) S.1 := by
  funext i l x
  change matS (Mdl.bas V) S.1 i l x + matS (Mdl.bas V) S.1 i l x + -1 * matS (Mdl.bas V) S.1 i l x = _
  ring

theorem dOp_congr {n : ℕ} {J' : Fin n → Fin n → ℝ} {Z Z' : Fin n → Fin n → ℝ × ℝ → ℝ} (e : Z = Z') (hZ : IsCoefMat Z) (hZ' : IsCoefMat Z') : dOp k hδ J' Z hZ = dOp k hδ J' Z' hZ' := by subst e; rfl

/-- **The gluing maps on the cylinder take `D_S + N_R` to `D_S ⊕ N_S`.** -/
theorem model_intertwines (hδ0 : 0 < δ) (h0 : ∀ ν ∈ specSet (SFT.Fredholm.asymOp J S.1), |ν| ≤ δ → ν = 0) {R : ℝ} (hR : 6 ≤ R) (u : P (finrank ℝ V) (k + 1) hδ) :
    mulM (finrank ℝ V) k hδ h (B (finrank ℝ V) k hδ R (cylS J S k hδ u.1, cylS J S k hδ u.2) + nN h (Mdl.bas V) S.2.2 lam (B (finrank ℝ V) (k + 1) hδ R u)) =
      (cylS J S k hδ (gluW h lam (B (finrank ℝ V) (k + 1) hδ R u)), dAnti (Mdl.bas V) J k hδ S.2.1 S.2.2 isCutoff_stdCutoff
        ((mulM (finrank ℝ V) (k + 1) hδ h (B (finrank ℝ V) (k + 1) hδ R u)).2 + -cutL (Mdl.bas V) J (k + 1) hδ S.2.2 (test_w₁ h) (avP lam (B (finrank ℝ V) (k + 1) hδ R u)), avP lam (B (finrank ℝ V) (k + 1) hδ R u))) := by
  have e := tot_intertwines (b := Mdl.bas V) S.2.2 h (neckCoef_triv (b := Mdl.bas V) S.2.2) S.2.1 (isNeckOp_trivOp (b := Mdl.bas V) (k := k) (hδ := hδ) S.2.2 hδ0 h0 S.2.1) (farC_eta S.2.2) lam hR (u, ((0 : kerLoops J S.1), (0 : kerLoops J S.1)))
  have e1 : (neckOp (b := Mdl.bas V) (trivOp (Mdl.bas V) k hδ S.2.2 hδ0 h0 S.2.1) S.2.2 h lam R).1 (u, ((0 : kerLoops J S.1), (0 : kerLoops J S.1))) = (cylS J S k hδ u.1, cylS J S k hδ u.2) + loc R (nN h (Mdl.bas V) S.2.2 lam) u := by
    change (cylS J S k hδ u.1, cylS J S k hδ u.2) + colC S.2.2 (neckCoef_triv (b := Mdl.bas V) S.2.2) (farC (Mdl.bas V) J k hδ S.2.2) 0 + loc R (nN h (Mdl.bas V) S.2.2 lam) u = _
    rw [map_zero, add_zero]
  rw [e1, map_add (B (finrank ℝ V) k hδ R), loc_apply, ContinuousLinearEquiv.apply_symm_apply, totL_apply] at e
  refine e.symm.trans (Prod.ext ?_ rfl)
  rw [gluedL_apply]
  simp only [map_zero, add_zero]
  change dOp k hδ (matJ (Mdl.bas V) J) (glZ _ _ _ R) _ _ + 0 = dOp k hδ (matJ (Mdl.bas V) J) _ _ _
  rw [add_zero]
  exact DFunLike.congr_fun (dOp_congr (glZ_triv R) _ _) _

end Model

namespace NeckSurf

variable {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {B' : W'.EndBundle F}
  {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X'.S → F →L[ℝ] E2 →L[ℝ] F} {a : SurfLoc B B' A A'} {𝒩 : Type} {V : 𝒩 → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
  {Φ : Bool → ∀ i, B.Frame (V i) A} {J : ∀ i, ComplexStr (V i)} {R : 𝒩 → ℝ} (N : NeckSurf a Φ J R) {ℓ m : ℕ} {δ : 𝒩 → ℝ} {hδ : ∀ i, 0 ≤ δ i}
  {hB : B.IsMatched} {hB' : B'.IsMatched} {hℓ : 2 ≤ ℓ} {eδ : ∀ b i, W.w m (Φ b i).x = δ i} {S : ∀ i, SmLoop (V i)} [∀ i, FiniteDimensional ℝ (kerLoops (J i) (S i).1)] [Fintype 𝒩] [DecidableEq 𝒩]
  {ρ θ : ℝ → ℝ} {hM : NeckMatrix ρ θ} {lam : ∀ i, Mdl.Sp (V i) (ℓ + m + 1) (hδ i) →L[ℝ] kerLoops (J i) (S i).1}

/-! ## 2. The operator on `X` -/

/-- The pair in the neck `i`, in the coordinates of the middle: the operator of the model at `(k, h)` with the term `G` of order zero. -/
def midV (hM : NeckMatrix ρ θ) (lam : ∀ i, Mdl.Sp (V i) (ℓ + m + 1) (hδ i) →L[ℝ] kerLoops (J i) (S i).1) (i : 𝒩) {G : ℝ × ℝ → V i →L[ℝ] V i} (hG : IsCoefMat (matG G)) (u : P (finrank ℝ (V i)) (ℓ + m + 1) (hδ i)) (k : kerLoops (J i) (S i).1) : P (finrank ℝ (V i)) (ℓ + m) (hδ i) :=
  SFT.Orientation.B _ _ (hδ i) (R i) (cylS (J i) (S i) (ℓ + m) (hδ i) u.1, cylS (J i) (S i) (ℓ + m) (hδ i) u.2) + nN hM (Mdl.bas (V i)) (S i).2.2 (lam i) (SFT.Orientation.B _ _ (hδ i) (R i) u) +
    winF hM hG (lowN _ (ℓ + m) (hδ i) (gluW hM (lam i) (SFT.Orientation.B _ _ (hδ i) (R i) u)) + cutL (Mdl.bas (V i)) (J i) (ℓ + m) (hδ i) (S i).2.2 test_Psi k)

/-- The gluing map takes `midV` to the operators on the glued and on the anti-glued part. -/
theorem mulM_midV (h0 : ∀ i, 0 < δ i) (gap : ∀ i, ∀ ν ∈ specSet (SFT.Fredholm.asymOp (J i) (S i).1), |ν| ≤ δ i → ν = 0) (hR : ∀ i, 7 ≤ R i) (i : 𝒩) {G : ℝ × ℝ → V i →L[ℝ] V i} (hG : IsCoefMat (matG G)) (x : Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) :
    mulM _ _ (hδ i) hM (midV (R := R) hM lam i hG (N.ny hδ hB hℓ eδ i x.2) (x.1 i)) =
      (cylS (J i) (S i) (ℓ + m) (hδ i) (gluW hM (lam i) (SFT.Orientation.B _ _ (hδ i) (R i) (N.ny hδ hB hℓ eδ i x.2))) +
        mulG (ℓ + m) (hδ i) G hG (lowN _ (ℓ + m) (hδ i) (gluW hM (lam i) (SFT.Orientation.B _ _ (hδ i) (R i) (N.ny hδ hB hℓ eδ i x.2))) + cutL (Mdl.bas (V i)) (J i) (ℓ + m) (hδ i) (S i).2.2 test_Psi (x.1 i)),
       (antiOp (Mdl.bas (V i)) (ℓ + m) (hδ i) (S i).2.2 (h0 i) (gap i) (S i).2.1).1 (N.nt hδ hB hℓ eδ hM lam i x).2) := by
  rw [midV, map_add, model_intertwines hM (lam i) (h0 i) (gap i) (by linarith [hR i])]
  have e : ∀ f, mulM _ _ (hδ i) hM (winF hM hG f) = (mulG (ℓ + m) (hδ i) G hG f, 0) := fun f => (mulM _ _ (hδ i) hM).apply_symm_apply _
  rw [e]
  refine Prod.ext rfl ((add_zero _).trans ?_)
  exact congrArg (dAnti (Mdl.bas (V i)) (J i) (ℓ + m) (hδ i) (S i).2.1 (S i).2.2 isCutoff_stdCutoff) (congrArg Prod.snd (totL_apply (U := PUnit.{1}) (b := Mdl.bas (V i)) (S i).2.2 hM (lam i) (R i) (N.nx hδ hB hℓ eδ i x))).symm

variable {D' : ScOperator (sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B'.sp ℓ hℓ)} (hD' : ∀ m v y, B'.ev hℓ m y (D' m v) = B'.cr A' (fun z => sev hB' (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
  {β : Csts J S →L[ℝ] (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m} {T : (Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) ≃L[ℝ] ((sec hB' (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) × Anti J S (ℓ + m + 1) hδ}
  {T' : ((B.sp ℓ hℓ) m) ≃L[ℝ] ((B'.sp ℓ hℓ) m) × AntiF V (ℓ + m) hδ} (hT : N.GlueS hδ hB hB' hℓ eδ hM lam β T) (hT' : N.GlueF hδ hℓ eδ hM T')

include hT in
/-- **The operator of the glued surface in the neck**: at `T (k, h)` it is the glued part of `midV`. -/
theorem cr_mid (h0 : ∀ i, 0 < δ i) (gap : ∀ i, ∀ ν ∈ specSet (SFT.Fredholm.asymOp (J i) (S i).1), |ν| ≤ δ i → ν = 0) (hR : ∀ i, 7 ≤ R i) {G : ∀ i, ℝ × ℝ → V i →L[ℝ] V i} (hG : ∀ i, IsCoefMat (matG (G i)))
    (eG : ∀ i (q : ℝ × ℝ), |q.1| ≤ 3 → G i q = N.zn i q - (S i).1 (q.2 : S¹)) (x : Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (i : 𝒩) {q : ℝ × ℝ} (hq3 : |q.1| ≤ 3) :
    (2 : ℝ) • N.Λ' i (N.pt i q) (B'.cr A' (fun z => sev hB' (hℓ.trans (Nat.le_succ ℓ)) m z (T x).1) (N.pt i q) (N.vs i (N.pt i q))) = Mdl.val (show 2 ≤ ℓ + m by omega) (mulM _ _ (hδ i) hM (midV (R := R) hM lam i (hG i) (N.ny hδ hB hℓ eδ i x.2) (x.1 i))).1 q := by
  have hk : 2 ≤ ℓ + m := by omega
  have hk1 : 2 ≤ ℓ + m + 1 := by omega
  have hq : |q.1| < 6 := by linarith
  have hy := pt_mem (N := N) (i := i) hq
  have hW := N.free i _ hy
  set w := gluW hM (lam i) (SFT.Orientation.B _ _ (hδ i) (R i) (N.ny hδ hB hℓ eδ i x.2)) with hw
  -- the glued section near `q`
  have g0 : ∀ p : ℝ × ℝ, |p.1| < 6 → Mdl.val hk1 (N.nt hδ hB hℓ eδ hM lam i x).1.1 p = Mdl.val hk1 w p + (x.1 i).1 (p.2 : S¹) := fun p hp => by
    obtain ⟨p1, p2⟩ := abs_lt.1 hp
    refine (val_totL_fst hk1 hM (lam i) (R i) _ p).trans ?_
    rw [kR_one hM (by linarith [hR i]) (by linarith [hR i]), one_smul, ← add_assoc]
    refine congrArg (· + _) (Eq.symm ?_)
    rw [hw, gluW_apply]
    exact ((Mdl.valL hk1 p).map_add _ _).trans (congrArg₂ (· + ·) rfl (Filler.val_cutL' hk1 (test_w₀ hM) _ p))
  have k1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (x.1 i).1 (t : S¹)) ((J i).J ((S i).1 (t : S¹) ((x.1 i).1 (t : S¹)))) t := fun t => by
    have := (mem_kerLoops.1 (x.1 i).2) t
    rwa [zero_smul, add_zero] at this
  have k2 : HasFDerivAt (fun p : ℝ × ℝ => (x.1 i).1 (p.2 : S¹)) ((ContinuousLinearMap.toSpanSingleton ℝ ((J i).J ((S i).1 (q.2 : S¹) ((x.1 i).1 (q.2 : S¹))))) ∘L ContinuousLinearMap.snd ℝ ℝ ℝ) q := (k1 q.2).hasFDerivAt.comp q hasFDerivAt_snd
  have dw := (Mdl.contDiff_val (by omega) w).differentiable one_ne_zero q
  have g1 := cr_neck (N := N) (i := i) (A' := A') (h := fun z => sev hB' (hℓ.trans (Nat.le_succ ℓ)) m z (T x).1) (v := fun p => Mdl.val hk1 w p + (x.1 i).1 (p.2 : S¹)) hq (mdiff_sev hB' hℓ _ m _ hW)
    (dw.add k2.differentiableAt) fun p hp => by rw [← g0 p hp]; exact hT.neck x i p hp
  rw [fderiv_fun_add dw k2.differentiableAt, k2.fderiv] at g1
  rw [N.mulM_midV h0 gap hR i (hG i) x, g1]
  symm
  refine ((Mdl.valL hk q).map_add _ _).trans ?_
  change Mdl.val hk (cylS (J i) (S i) (ℓ + m) (hδ i) w) q + Mdl.val hk (mulG (ℓ + m) (hδ i) (G i) (hG i) _) q = _
  have g3 := val_dOpG hk (J i) (isCoef_matS (S i).2.2) (Y := fun p => (S i).1 (p.2 : S¹)) (fun _ _ _ => rfl) w q
  rw [show Mdl.val hk (cylS (J i) (S i) (ℓ + m) (hδ i) w) q = _ from g3, val_mulG, eG i q hq3]
  have g4 : Mdl.val hk (lowN _ (ℓ + m) (hδ i) w + cutL (Mdl.bas (V i)) (J i) (ℓ + m) (hδ i) (S i).2.2 test_Psi (x.1 i)) q = Mdl.val hk1 w q + (x.1 i).1 (q.2 : S¹) := by
    refine ((Mdl.valL hk q).map_add _ _).trans (congrArg₂ (· + ·) (Filler.val_lowN hk w q) ?_)
    refine (Filler.val_cutL' hk _ _ q).trans ?_
    rw [Psi_one (by linarith), one_smul]
  rw [g4]
  simp only [_root_.add_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.toSpanSingleton_apply, zero_smul, one_smul, map_add, (J i).sq, add_zero]
  abel

include hD' hT hT' in
/-- **The operator of the glued surface, on `X`.** Let `ζ` be a form on `X` which is `D (h + β k)` where `τ⁻¹` is defined, and which has in the middle of the necks and beyond it the values of the operator of the model with the term `G = z - S(t)` of order zero, `z` the coefficient of `D'` in the frames. Then `T' ζ = (D' ⊕ N_S) T (k, h)`. -/
theorem glued_eq (h0 : ∀ i, 0 < δ i) (gap : ∀ i, ∀ ν ∈ specSet (SFT.Fredholm.asymOp (J i) (S i).1), |ν| ≤ δ i → ν = 0) (hR : ∀ i, 7 ≤ R i) {G : ∀ i, ℝ × ℝ → V i →L[ℝ] V i} (hG : ∀ i, IsCoefMat (matG (G i)))
    (eG : ∀ i (q : ℝ × ℝ), |q.1| ≤ 3 → G i q = N.zn i q - (S i).1 (q.2 : S¹)) (x : Csts J S × (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (ζ : (B.sp ℓ hℓ) m)
    (hζ : ∀ y ∈ a.τ.target, y ∉ W.pts → B.ev hℓ m y ζ = B.cr A (fun z => sev hB (hℓ.trans (Nat.le_succ ℓ)) m z (x.2 + β x.1)) y)
    (hζ' : ∀ i b q, R i - 1 ≤ (pos b (R i) q).1 → Mdl.val (show 2 ≤ ℓ + m by omega) (cmp b (SFT.Orientation.B _ _ (hδ i) (R i) (N.nz hδ hℓ eδ i ζ))) q = Mdl.val (show 2 ≤ ℓ + m by omega) (cmp b (midV (R := R) hM lam i (hG i) (N.ny hδ hB hℓ eδ i x.2) (x.1 i))) q) :
    T' ζ = (D' m (T x).1, fun i => (antiOp (Mdl.bas (V i)) (ℓ + m) (hδ i) (S i).2.2 (h0 i) (gap i) (S i).2.1).1 ((T x).2 i)) := by
  have hk : 2 ≤ ℓ + m := by omega
  have hk1 : 2 ≤ ℓ + m + 1 := by omega
  -- the values of the glued and of the anti-glued part of `ζ`
  have val2 : ∀ i q, Mdl.val hk (N.ntF hδ hℓ eδ hM i ζ).2 q = Mdl.val hk (mulM _ _ (hδ i) hM (midV (R := R) hM lam i (hG i) (N.ny hδ hB hℓ eδ i x.2) (x.1 i))).2 q := fun i q => by
    refine (val_mulM hk hM _ q).2.trans (Eq.trans ?_ (val_mulM hk hM _ q).2.symm)
    refine congrArg₂ (· - ·) ?_ ?_
    · rcases le_or_gt 1 q.1 with h | h
      · rw [show mC ρ θ 1 q.1 = 0 from fc_right hM h, zero_smul, zero_smul]
      · exact congrArg _ (hζ' i false q (by change R i - 1 ≤ R i - q.1; linarith))
    · rcases le_or_gt q.1 (-1) with h | h
      · rw [show mS ρ θ 1 q.1 = 0 from fs_left hM h, zero_smul, zero_smul]
      · exact congrArg _ (hζ' i true q (by change R i - 1 ≤ q.1 + R i; linarith))
  have val1 : ∀ i (q : ℝ × ℝ), |q.1| ≤ 1 → Mdl.val hk (N.ntF hδ hℓ eδ hM i ζ).1 q = Mdl.val hk (mulM _ _ (hδ i) hM (midV (R := R) hM lam i (hG i) (N.ny hδ hB hℓ eδ i x.2) (x.1 i))).1 q := fun i q hq => by
    obtain ⟨q1, q2⟩ := abs_le.1 hq
    refine (val_mulM hk hM _ q).1.trans (Eq.trans ?_ (val_mulM hk hM _ q).1.symm)
    exact congrArg₂ (· + ·) (congrArg _ (hζ' i true q (by change R i - 1 ≤ q.1 + R i; linarith))) (congrArg _ (hζ' i false q (by change R i - 1 ≤ R i - q.1; linarith)))
  have core : ∀ y ∈ a.τ.source, y ∉ W'.pts → B'.ev hℓ m y (T' ζ).1 = B'.ev hℓ m y (D' m (T x).1) := fun y hy hW => by
    rw [hT'.core _ y hy, hD', hζ _ (a.τ.map_source hy) (a.notMem hy hW)]
    exact (cr_core hy hW (mdiff_sev hB hℓ _ m _ (a.notMem hy hW)) fun z hz => hT.core x z hz).symm
  refine Prod.ext (N.form_extG (hℓ := hℓ) core fun i q hq => ?_) (funext fun i => ?_)
  · by_cases hs : N.pt i q ∈ a.τ.source
    · rw [core _ hs (N.free i _ (pt_mem hq))]
    have hq1 : |q.1| ≤ 1 := by
      by_contra hc
      rcases lt_abs.1 (not_le.1 hc) with h | h
      · exact hs (N.core false i q (lt_pos hq false) ((pos_bd.2 rfl).2 h)).1
      · exact hs (N.core true i q (lt_pos hq true) ((pos_bd.1 rfl).2 (by linarith))).1
    have hy := pt_mem (N := N) (i := i) hq
    have hW := N.free i _ hy
    have g6 : N.Λ i (N.pt i q) (N.Λ' i (N.pt i q) (B'.ev hℓ m (N.pt i q) (D' m (T x).1) (N.vs i (N.pt i q)))) = B'.ev hℓ m (N.pt i q) (D' m (T x).1) (N.vs i (N.pt i q)) := by
      rw [N.proj i _ hy]; exact (B'.ev_mem_forms _).1.proj hW _
    refine smul_right_injective F (two_ne_zero (α := ℝ)) ?_
    change (2 : ℝ) • _ = (2 : ℝ) • _
    rw [hT'.neck ζ i q hq, val1 i q hq1, ← g6, hD', ← map_smul]
    exact congrArg _ (N.cr_mid hT h0 gap hR hG eG x i (by linarith)).symm
  · refine (hT'.anti ζ i).trans (Eq.trans (Mdl.val_injective hk fun q => val2 i q) ?_)
    rw [N.mulM_midV h0 gap hR i (hG i) x]
    exact congrArg (antiOp (Mdl.bas (V i)) (ℓ + m) (hδ i) (S i).2.2 (h0 i) (gap i) (S i).2.1).1 (hT.anti x i).symm

end NeckSurf

end SFT.Orientation
