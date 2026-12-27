import SFT.Orientation.NeckCapMap

/-!
# The two caps of an orbit with a common constant

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15.

A positive and a negative end at the same orbit have the operators `C_S`, `C_{S~}` on `ℂ ⊕ ξ`, `S` the loop of the orbit. Their orientations are `o_ℂ ⊕ o` and `o_ℂ ⊕ o⁻`. The total gluing map with the common constant in `ℂ` takes the pair, the negative end first, and the constant to an operator on the whole cylinder with a trivial loop at both ends and to an isomorphism.

* `exists_near_sum`, `exists_near_zero`: the orientations on `ℂ ⊕ ξ` in the two components.
* `capTot`: the total gluing map `(κ, (y, x)) ↦ (⊕(x, y~, κ), ⊖(x, y~, κ))`; **`near_caps`**: the operators.
* **`glue_caps`**: it takes `κ_ℂ ∧ (o_ℂ ⊕ o⁻) ⊕ (o_ℂ ⊕ o)` to `o_ℂ ⊕ (1 ⊗ 1*)`, for every matrix of cut-off functions, every mean value and every length of the neck. There is no sign.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped ContDiff Topology RealInnerProductSpace
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm
open Polyfold.ZhouLine (IsTest1)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V} {k : ℕ} {d : ℝ} {S : SmLoop V}

/-! ## 1. The two components -/

/-- The orientation `o_ℂ ⊕ o` in the two components. -/
theorem exists_near_sum (hk : 2 ≤ k) (zc : CapGap iStr (Mdl.zeroLoop ℂ) d) (a : CapGap J₀ S d) (a'' : CapGap (sumCS J₀) (sumSmLoop S) d) {S' : SmLoop (SumV V)} (a' : CapGap (sumCS J₀) S' d) (e : sumSmLoop S = S') :
    ∃ s : Near (sumSp V (show 2 ≤ k + 1 by omega) a.pos.le) (sumSp V hk a.pos.le) (capF a' k) (prodOp (capF zc k) (capF a k)), ∀ o, glue s (loopOr a'' a' rfl e (sumOr hk a a'' o)) = sumRay (zeroOr hk zc) o := by
  subst e
  have t := near_of_eq (capOp_sumSp_symm hk zc a a'')
  refine ⟨near_of_eq (capOp_sumSp hk zc a a''), fun o => ?_⟩
  rw [loopOr_rfl, sumOr, ← glue_eq_conjOr t (capOp_sumSp_symm hk zc a a'')]
  exact (glue_congr _ t.symm (fun _ => rfl) (fun _ => rfl) _).trans (glue_symm_glue t _)

/-- The complex orientation of `C_0` in the two components. -/
theorem exists_near_zero (hk : 2 ≤ k) (zc : CapGap iStr (Mdl.zeroLoop ℂ) d) (zv : CapGap J₀ (Mdl.zeroLoop V) d) (zS : CapGap (sumCS J₀) (Mdl.zeroLoop (SumV V)) d) :
    ∃ s : Near (sumSp V (show 2 ≤ k + 1 by omega) zc.pos.le) (sumSp V hk zc.pos.le) (capF zS k) (prodOp (capF zc k) (capF zv k)), glue s (zeroOr hk zS) = sumRay (zeroOr hk zc) (zeroOr hk zv) := by
  have e : ∀ u, (prodOp (capF zc k) (capF zv k)).1 (sumSp V (show 2 ≤ k + 1 by omega) zc.pos.le u) = sumSp V hk zc.pos.le ((capF zS k).1 u) := fun u =>
    Prod.ext (capOp_mapL hk (S := Mdl.zeroLoop (SumV V)) (S' := Mdl.zeroLoop ℂ) fstS_J (fun _ _ => map_zero (fstS V)) u) (capOp_mapL hk (S := Mdl.zeroLoop (SumV V)) (S' := Mdl.zeroLoop V) sndS_J (fun _ _ => map_zero (sndS V)) u)
  refine ⟨near_of_eq e, ?_⟩
  refine Eq.trans ?_ (sumRay_cxOr (jN_sq (J₀ := iStr) (by omega)) (jN_sq hk) (capOp_zero_jN hk) (jN_sq (J₀ := J₀) (by omega)) (jN_sq hk) (capOp_zero_jN hk)).symm
  exact glue_complex (near_of_eq e) _ _ _ _ (capOp_zero_jN hk) _ (fun u => Prod.ext (jN_mapL (by omega) fstS_J u).symm (jN_mapL (by omega) sndS_J u).symm) fun u => Prod.ext (jN_mapL hk fstS_J u).symm (jN_mapL hk sndS_J u).symm

/-! ## 2. The total gluing map of the caps -/

section Tot

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {J : ComplexStr W} {S' : SmLoop W} [FiniteDimensional ℝ (kerLoops J S'.1)] {ρ θ : ℝ → ℝ} (hM : NeckMatrix ρ θ) {hd : 0 ≤ d}

/-- `X ≅ X × 0`. -/
def punE (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : X ≃L[ℝ] (X × PUnit.{1}) := .equivOfInverse (ContinuousLinearMap.inl ℝ X PUnit.{1}) (ContinuousLinearMap.fst ℝ X PUnit.{1}) (fun _ => rfl) fun _ => rfl

/-- `(κ, (y, x)) ↦ ((x, y~), (κ, 0))`. -/
def capPre (k : ℕ) (hd : 0 ≤ d) (J : ComplexStr W) (S' : SmLoop W) : (kerLoops J S'.1 × (Mdl.Sp W k hd × Mdl.Sp W k hd)) ≃L[ℝ] (P (finrank ℝ W) k hd × (kerLoops J S'.1 × PUnit.{1})) :=
  (ContinuousLinearEquiv.prodComm ℝ _ _).trans (((ContinuousLinearEquiv.prodComm ℝ (Mdl.Sp W k hd) (Mdl.Sp W k hd)).trans ((ContinuousLinearEquiv.refl ℝ _).prodCongr (reflE _ k hd))).prodCongr (punE _))

variable {lam : Mdl.Sp W (k + 1) hd →L[ℝ] kerLoops J S'.1} {μ : (ℝ → ℝ) → ℝ} (hl : IsAverage (b := Mdl.bas W) S'.2.2 lam μ)

/-- **The total gluing map of the caps.** -/
def capTot {R : ℝ} (hR : 4 ≤ R) : (kerLoops J S'.1 × (Mdl.Sp W (k + 1) hd × Mdl.Sp W (k + 1) hd)) ≃L[ℝ] (Mdl.Sp W (k + 1) hd × (Mdl.Sp W (k + 1) hd × kerLoops J S'.1)) :=
  ((capPre (k + 1) hd J S').trans (totE S'.2.2 hM hl PUnit.{1} hR)).trans ((punE _).symm.prodCongr (ContinuousLinearEquiv.refl ℝ _))

theorem capTot_eq {R : ℝ} (hR : 4 ≤ R) (q : kerLoops J S'.1 × (Mdl.Sp W (k + 1) hd × Mdl.Sp W (k + 1) hd)) :
    capTot hM hl hR q = ((totL lam S'.2.2 (Mdl.bas W) PUnit.{1} hM R ((q.2.2, reflE _ (k + 1) hd q.2.1), (q.1, 0))).1.1, (totL lam S'.2.2 (Mdl.bas W) PUnit.{1} hM R ((q.2.2, reflE _ (k + 1) hd q.2.1), (q.1, 0))).2) := rfl

theorem capTot_apply {R : ℝ} (hR : 4 ≤ R) (q : kerLoops J S'.1 × (Mdl.Sp W (k + 1) hd × Mdl.Sp W (k + 1) hd)) :
    capTot hM hl hR q = ((capHat _ (k + 1) hd hM (reflE _ (k + 1) hd) R q.2).1 + (cutL (Mdl.bas W) J (k + 1) hd S'.2.2 (test_w₀ hM) (avP lam (B _ (k + 1) hd R (q.2.2, reflE _ (k + 1) hd q.2.1))) + cutL (Mdl.bas W) J (k + 1) hd S'.2.2 (test_kR hM R) q.1),
      ((capHat _ (k + 1) hd hM (reflE _ (k + 1) hd) R q.2).2 + -cutL (Mdl.bas W) J (k + 1) hd S'.2.2 (test_w₁ hM) (avP lam (B _ (k + 1) hd R (q.2.2, reflE _ (k + 1) hd q.2.1))), avP lam (B _ (k + 1) hd R (q.2.2, reflE _ (k + 1) hd q.2.1)))) := by
  rw [capTot_eq, totL_apply]; rfl

/-- The operator on the glued cylinder is `C_0` up to a compact operator, for every length of the neck. -/
theorem cpt_glZ_zero (hk : 2 ≤ k) (S' : SmLoop W) (z : CapGap J (Mdl.zeroLoop W) d) (R : ℝ) :
    IsCompactOperator (dOp k z.pos.le (matJ (Mdl.bas W) J) (glZ (SmLoop.canZ (Mdl.bas W) (Mdl.zeroLoop W) S' 0) (SmLoop.canZ (Mdl.bas W) S' (Mdl.zeroLoop W) 0) (matS (Mdl.bas W) S'.1) R) ((neckCoef_cap S').isCoef_glZ R) - (capF z k).1) := by
  set Z := glZ (SmLoop.canZ (Mdl.bas W) (Mdl.zeroLoop W) S' 0) (SmLoop.canZ (Mdl.bas W) S' (Mdl.zeroLoop W) 0) (matS (Mdl.bas W) S'.1) R with hZe
  have hZ : IsCoefMat Z := (neckCoef_cap S').isCoef_glZ R
  have z0 : ∀ i l (x : ℝ × ℝ), matS (Mdl.bas W) (Mdl.zeroLoop W).1 i l x = 0 := fun _ _ _ => inner_zero_right _
  have hZ0 : ∀ i l (x : ℝ × ℝ), |R| + 1 < |x.1| → Z i l x = 0 := fun i l x hx => by
    have r1 := le_abs_self R
    have r2 := neg_abs_le R
    change SmLoop.canZ (Mdl.bas W) (Mdl.zeroLoop W) S' 0 i l (x.1 - -R, x.2) + SmLoop.canZ (Mdl.bas W) S' (Mdl.zeroLoop W) 0 i l (x.1 - R, x.2) + -1 * matS (Mdl.bas W) S'.1 i l x = 0
    rcases lt_abs.1 hx with h1 | h1
    · rw [SmLoop.canZ_right _ _ i l (by change 0 + 1 ≤ x.1 - -R; linarith), SmLoop.canZ_right _ _ i l (by change 0 + 1 ≤ x.1 - R; linarith), z0]
      change matS (Mdl.bas W) S'.1 i l x + 0 + _ = 0; ring
    · rw [SmLoop.canZ_left _ _ i l (by change x.1 - -R ≤ 0 - 1; linarith), SmLoop.canZ_left _ _ i l (by change x.1 - R ≤ 0 - 1; linarith), z0]
      change 0 + matS (Mdl.bas W) S'.1 i l x + _ = 0; ring
  have key := isCompactOperator_mulMat_lowH z.pos.le hZ (k := k) hZ0
  refine cast (congrArg IsCompactOperator (funext fun u => funext fun i => ?_)) key
  have h1 := dOp_sub_dOp (m := k) (hδ := z.pos.le) (J' := matJ (Mdl.bas W) J) hZ (fun _ _ => IsCoef.const 0) hZ (fun _ _ _ => (zero_add _).symm) u i
  change mulMat k z.pos.le Z hZ (lowN _ k z.pos.le u) i = dOp k z.pos.le (matJ (Mdl.bas W) J) Z hZ u i - Mdl.capOp J (Mdl.zeroLoop W) k z.pos.le u i
  rw [capOp_zero, h1, add_sub_cancel_left, mulMat_apply]; rfl

set_option maxHeartbeats 1000000 in
/-- **The operators of the two caps and the total gluing map.** -/
theorem near_caps (hk : 2 ≤ k) (a : CapGap J S' d) (b : CapGap J S'.neg d) (z : CapGap J (Mdl.zeroLoop W) d) (h0 : ∀ ν ∈ specSet (Fredholm.asymOp J S'.1), |ν| ≤ d → ν = 0) (B₀ : kerLoops J S'.1 →L[ℝ] Mdl.Sp W k hd × Mdl.Sp W k hd) {R : ℝ} (hR4 : 4 ≤ R) (hR : 6 ≤ R) :
    Near (capTot hM hl hR4) (capHat (finrank ℝ W) k hd hM (reflE' _ k hd) R) (colsOp B₀ (prodOp (capF b k) (capF a k))) (prodOp (capF z k) (antiOp (Mdl.bas W) k hd S'.2.2 a.pos h0 S'.2.1)) := by
  let c := neckCoef_cap S'
  let Γ : P (finrank ℝ W) k hd ≃L[ℝ] P (finrank ℝ W) k hd := (B _ k hd R).trans (mulM _ k hd hM)
  let C₀ : (kerLoops J S'.1 × PUnit.{1}) →L[ℝ] P (finrank ℝ W) k hd := colC S'.2.2 c 0
  let T₀ : FredholmOp (P (finrank ℝ W) (k + 1) hd × (kerLoops J S'.1 × PUnit.{1})) (P (finrank ℝ W) k hd) := conjOp (ContinuousLinearEquiv.prodComm ℝ (kerLoops J S'.1 × PUnit.{1}) (P (finrank ℝ W) (k + 1) hd)) (ContinuousLinearEquiv.refl ℝ _) (colsOp C₀ (prodOp (capF a k) (revF hk b)))
  have t0 : ∀ v, T₀.1 v = C₀ v.2 + (prodOp (capF a k) (revF hk b)).1 v.1 := fun v => conjOp_spec (ContinuousLinearEquiv.prodComm ℝ (kerLoops J S'.1 × PUnit.{1}) (P (finrank ℝ W) (k + 1) hd)) (ContinuousLinearEquiv.refl ℝ _) (colsOp C₀ (prodOp (capF a k) (revF hk b))) (v.2, v.1)
  have hT : IsNeckOp J c (colC S'.2.2 c (0 : PUnit.{1} →L[ℝ] P (finrank ℝ W) k hd)) T₀ := fun v => (t0 v).trans (add_comm _ _)
  have hC : ∀ u : PUnit.{1}, eta₂ (finrank ℝ W) k hd ((0 : PUnit.{1} →L[ℝ] P (finrank ℝ W) k hd) u) = (0 : PUnit.{1} →L[ℝ] P (finrank ℝ W) k hd) u := fun u => map_zero _
  have F₃ := isFredholm_gluedL (b := Mdl.bas W) S'.2.2 hM c S'.2.1 hl hT hC hR4 hR
  have nt := near_tot (b := Mdl.bas W) S'.2.2 hM c a.pos h0 S'.2.1 hl hT hC hR4 hR F₃
  have c1 := nt.isCompact.comp_clm (capPre (k + 1) hd J S' : (kerLoops J S'.1 × (Mdl.Sp W (k + 1) hd × Mdl.Sp W (k + 1) hd)) →L[ℝ] (P (finrank ℝ W) (k + 1) hd × (kerLoops J S'.1 × PUnit.{1})))
  have c2 := ((cpt_glZ_zero hk S' z R).comp_clm (ContinuousLinearMap.fst ℝ _ _ ∘L (capTot hM hl hR4 : (kerLoops J S'.1 × (Mdl.Sp W (k + 1) hd × Mdl.Sp W (k + 1) hd)) →L[ℝ] (Mdl.Sp W (k + 1) hd × (Mdl.Sp W (k + 1) hd × kerLoops J S'.1))))).clm_comp (ContinuousLinearMap.inl ℝ (Mdl.Sp W k hd) (Mdl.Sp W k hd))
  let E₀ : kerLoops J S'.1 →L[ℝ] P (finrank ℝ W) k hd := (Γ : _ →L[ℝ] _) ∘L C₀ ∘L ContinuousLinearMap.inl ℝ _ _ - (capHat (finrank ℝ W) k hd hM (reflE' _ k hd) R : _ →L[ℝ] _) ∘L B₀
  have c3 := (isCompactOperator_of_locallyCompactSpace_dom (ContinuousLinearMap.fst ℝ (kerLoops J S'.1) (Mdl.Sp W (k + 1) hd × Mdl.Sp W (k + 1) hd))).clm_comp E₀
  refine near_of_isCompact ?_
  refine (congrArg (fun f : (kerLoops J S'.1 × (Mdl.Sp W (k + 1) hd × Mdl.Sp W (k + 1) hd)) → Mdl.Sp W k hd × Mdl.Sp W k hd => IsCompactOperator f) (funext fun q => ?_)).mp ((c1.sub c2).add c3)
  obtain ⟨κ, y, x⟩ := q
  set u := (capTot hM hl hR4 (κ, (y, x))) with hu
  have g0 : gluedL J c (0 : PUnit.{1} →L[ℝ] P (finrank ℝ W) k hd) hM R (u.1, PUnit.unit) = dOp k hd (matJ (Mdl.bas W) J) (glZ (SmLoop.canZ (Mdl.bas W) (Mdl.zeroLoop W) S' 0) (SmLoop.canZ (Mdl.bas W) S' (Mdl.zeroLoop W) 0) (matS (Mdl.bas W) S'.1) R) (c.isCoef_glZ R) u.1 := by
    rw [gluedL_apply]
    change _ + (mulM _ k hd hM (B _ k hd R 0)).1 = _
    rw [map_zero, map_zero]; exact add_zero _
  have g1 : T₀.1 (capPre (k + 1) hd J S' (κ, (y, x))) = C₀ (κ, 0) + ((capF a k).1 x, reflE' _ k hd ((capF b k).1 y)) := (t0 _).trans (congrArg (fun w => C₀ (κ, 0) + ((capF a k).1 x, w)) (revF_refl hk b y))
  have g2 : capHat (finrank ℝ W) k hd hM (reflE' _ k hd) R ((colsOp B₀ (prodOp (capF b k) (capF a k))).1 (κ, (y, x))) = capHat (finrank ℝ W) k hd hM (reflE' _ k hd) R (B₀ κ) + Γ ((capF a k).1 x, reflE' _ k hd ((capF b k).1 y)) := by
    rw [colsOp_apply, map_add]; rfl
  change (gluedL J c (0 : PUnit.{1} →L[ℝ] P (finrank ℝ W) k hd) hM R (u.1, PUnit.unit), (antiOp (Mdl.bas W) k hd S'.2.2 a.pos h0 S'.2.1).1 u.2) - Γ (T₀.1 (capPre (k + 1) hd J S' (κ, (y, x))))
    - (dOp k hd (matJ (Mdl.bas W) J) _ (c.isCoef_glZ R) u.1 - (capF z k).1 u.1, 0) + (Γ (C₀ (κ, 0)) - capHat (finrank ℝ W) k hd hM (reflE' _ k hd) R (B₀ κ))
    = ((capF z k).1 u.1, (antiOp (Mdl.bas W) k hd S'.2.2 a.pos h0 S'.2.1).1 u.2) - capHat (finrank ℝ W) k hd hM (reflE' _ k hd) R ((colsOp B₀ (prodOp (capF b k) (capF a k))).1 (κ, (y, x)))
  rw [g0, g1, g2, map_add]
  generalize Γ (C₀ (κ, 0)) = A₁
  generalize Γ ((capF a k).1 x, reflE' _ k hd ((capF b k).1 y)) = A₂
  generalize capHat (finrank ℝ W) k hd hM (reflE' _ k hd) R (B₀ κ) = A₃
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_sub]; abel
  · simp only [Prod.snd_add, Prod.snd_sub]; abel

/-- The gluing action does not depend on the matrix and the mean value. -/
theorem glue_capTot_eq {ρ' θ' : ℝ → ℝ} (hM' : NeckMatrix ρ' θ') {lam' : Mdl.Sp W (k + 1) hd →L[ℝ] kerLoops J S'.1} {μ' : (ℝ → ℝ) → ℝ} (hl' : IsAverage (b := Mdl.bas W) S'.2.2 lam' μ') {R : ℝ} (hR : 4 ≤ R)
    {T : FredholmOp (kerLoops J S'.1 × (Mdl.Sp W (k + 1) hd × Mdl.Sp W (k + 1) hd)) (Mdl.Sp W k hd × Mdl.Sp W k hd)} {T' : FredholmOp (Mdl.Sp W (k + 1) hd × (Mdl.Sp W (k + 1) hd × kerLoops J S'.1)) (Mdl.Sp W k hd × Mdl.Sp W k hd)}
    (e : Near (capTot hM hl hR) (capHat _ k hd hM (reflE' _ k hd) R) T T') (e' : Near (capTot hM' hl' hR) (capHat _ k hd hM' (reflE' _ k hd) R) T T') (e'' : Near (capTot hM' hl hR) (capHat _ k hd hM' (reflE' _ k hd) R) T T') (r : Or T) : glue e r = glue e' r := by
  refine (glue_segment e e'' (fun t => ?_) (fun t => ?_) r).trans (glue_segment e'' e' (fun t => ?_) (fun t => ?_) r)
  · obtain ⟨ρ₁, θ₁, h₁, hc, hσ⟩ := hM.exists_mid hM' t
    exact ⟨capTot h₁ hl hR, fun q => by rw [capTot_eq, totL_affine S'.2.2 hM hM' h₁ hc hσ R]; rfl⟩
  · obtain ⟨ρ₁, θ₁, h₁, hc, hσ⟩ := hM.exists_mid hM' t
    exact ⟨capHat _ k hd h₁ (reflE' _ k hd) R, fun y => mulM_affine hM hM' h₁ hc hσ _⟩
  · exact ⟨capTot hM' (hl.mid S'.2.2 hl' t) hR, fun q => by rw [capTot_eq, totL_affine_lam S'.2.2 hM' t R]; rfl⟩
  · exact ⟨capHat _ k hd hM' (reflE' _ k hd) R, fun y => by rw [sub_self, smul_zero, add_zero]⟩

end Tot

/-! ## 3. The orientations -/

section Main

variable [FiniteDimensional ℝ (kerLoops (sumCS J₀) (sumSmLoop S).1)] [CompleteSpace (kerLoops (sumCS J₀) (sumSmLoop S).1)] (hk : 2 ≤ k) (a : CapGap J₀ S d) (b : CapGap J₀ S.neg d) (z : CapGap J₀ (Mdl.zeroLoop V) d) (h : ∀ μ ∈ specSet (Fredholm.asymOp J₀ S.1), d < |μ|)
  (a' : CapGap (sumCS J₀) (sumSmLoop S) d) (b'' : CapGap (sumCS J₀) (sumSmLoop S.neg) d) (b' : CapGap (sumCS J₀) (sumSmLoop S).neg d) (zS : CapGap (sumCS J₀) (Mdl.zeroLoop (SumV V)) d) (hS : ∀ ν ∈ specSet (Fredholm.asymOp (sumCS J₀) (sumSmLoop S).1), |ν| ≤ d → ν = 0)

/-- **The complex orientation of the constants** `(z, 0)`. -/
def cstOr (h0 : (0 : ℝ) ∉ specSet (Fredholm.asymOp J₀ S.1)) : Or (zK (kerLoops (sumCS J₀) (sumSmLoop S).1)) := kOr (cstJ h0) (cstJ_sq h0)

include a h in
theorem zero_notMem_spec : (0 : ℝ) ∉ specSet (Fredholm.asymOp J₀ S.1) := fun hm => by
  have h1 := h 0 hm
  rw [abs_zero] at h1; exact absurd h1 (not_lt.2 a.pos.le)

include hk in
/-- `D` on maps with antipodal constants, in the two components. -/
theorem sndS_anti (h0 : (0 : ℝ) ∉ specSet (Fredholm.asymOp J₀ S.1)) (q : Mdl.Sp (SumV V) (k + 1) a.pos.le × kerLoops (sumCS J₀) (sumSmLoop S).1) :
    mapL k a.pos.le (sndS V) ((antiOp (Mdl.bas (SumV V)) k a.pos.le (sumSmLoop S).2.2 a.pos hS (sumSmLoop S).2.1).1 q) = (midF J₀ S k a.pos h).1 (mapL (k + 1) a.pos.le (sndS V) q.1) := by
  change mapL k a.pos.le (sndS V) (dOp k a.pos.le _ _ _ q.1 + cutL (Mdl.bas (SumV V)) (sumCS J₀) k a.pos.le (sumSmLoop S).2.2 (isTest1_deriv_cut isCutoff_stdCutoff) (-q.2 - q.2)) = _
  rw [map_add, mapL_cutL_zero hk (sndS V) _ (fun t => sndS_ker h0 _ t), add_zero]
  exact (mapL_dS hk sndS_J sndS_S q.1).symm

theorem cxRel_anti (h0 : (0 : ℝ) ∉ specSet (Fredholm.asymOp J₀ S.1)) {q q' : Mdl.Sp (SumV V) (k + 1) a.pos.le × kerLoops (sumCS J₀) (sumSmLoop S).1} (h1 : CxRel (show 2 ≤ k + 1 by omega) q.1 q'.1) (h2 : q'.2 = cstJ h0 q.2) :
    CxRel hk ((antiOp (Mdl.bas (SumV V)) k a.pos.le (sumSmLoop S).2.2 a.pos hS (sumSmLoop S).2.1).1 q) ((antiOp (Mdl.bas (SumV V)) k a.pos.le (sumSmLoop S).2.2 a.pos hS (sumSmLoop S).2.1).1 q') := by
  change CxRel hk (dOp k a.pos.le _ _ _ q.1 + cutL (Mdl.bas (SumV V)) (sumCS J₀) k a.pos.le (sumSmLoop S).2.2 (isTest1_deriv_cut isCutoff_stdCutoff) (-q.2 - q.2)) (dOp k a.pos.le _ _ _ q'.1 + cutL (Mdl.bas (SumV V)) (sumCS J₀) k a.pos.le (sumSmLoop S).2.2 (isTest1_deriv_cut isCutoff_stdCutoff) (-q'.2 - q'.2))
  have e : -q'.2 - q'.2 = cstJ h0 (-q.2 - q.2) := by rw [h2, map_sub, map_neg]
  rw [e]
  exact h1.dS.add (CxRel.cutL h0 _ _)

set_option maxHeartbeats 800000 in
/-- **The gluing of the two caps with a common constant.** There is no sign, for even and for odd orbits. -/
theorem glue_caps (h0 : (0 : ℝ) ∉ specSet (Fredholm.asymOp J₀ S.1)) {ρ θ : ℝ → ℝ} (hM : NeckMatrix ρ θ) {lam : Mdl.Sp (SumV V) (k + 1) a.pos.le →L[ℝ] kerLoops (sumCS J₀) (sumSmLoop S).1} {μ : (ℝ → ℝ) → ℝ} (hl : IsAverage (b := Mdl.bas (SumV V)) (sumSmLoop S).2.2 lam μ)
    (B₀ : kerLoops (sumCS J₀) (sumSmLoop S).1 →L[ℝ] Mdl.Sp (SumV V) k a.pos.le × Mdl.Sp (SumV V) k a.pos.le) {R : ℝ} (hR4 : 4 ≤ R) (hR : 6 ≤ R)
    (o : Or (capF a k)) :
    glue (near_caps hM hl hk a' b' zS hS B₀ hR4 hR) (colsOr B₀ (cstOr h0) (sumRay (loopOr b'' b' rfl (sumSmLoop_neg S) (sumOr hk b b'' (negOr hk a b z h o))) (sumOr hk a a' o))) =
      sumRay (zeroOr hk zS) (unitOr (isIso_antiOp (b := Mdl.bas (SumV V)) (k := k) (hδ := a.pos.le) (sumSmLoop S).2.2 a.pos hS (sumSmLoop S).2.1)) := by
  have hl' := isAverage_avgL (J := sumCS J₀) (b := Mdl.bas (SumV V)) (m := k + 1) (hδ := a.pos.le) (sumSmLoop S).2.2
  have n1 := near_caps neckMatrix_rot hl hk a' b' zS hS B₀ hR4 hR
  have n2 := near_caps neckMatrix_rot hl' hk a' b' zS hS B₀ hR4 hR
  rw [glue_capTot_eq hM hl neckMatrix_rot hl' hR4 _ n2 n1]
  have zc : CapGap iStr (Mdl.zeroLoop ℂ) d := capGap_zero a.pos a.lt
  obtain ⟨s₁, e₁⟩ := exists_near_sum hk zc b b'' b' (sumSmLoop_neg S)
  obtain ⟨s₂, e₂⟩ := exists_near_sum hk zc a a' a' rfl
  obtain ⟨s, e⟩ := exists_near_zero hk zc z zS
  obtain ⟨hm, em⟩ := glue_capHat hk a b z h R
  have hk1 : 2 ≤ k + 1 := by omega
  have cz : ∀ {χ : ℝ → ℝ} (hχ : IsTest1 χ) (κ : kerLoops (sumCS J₀) (sumSmLoop S).1), mapL (k + 1) a.pos.le (sndS V) (cutL (Mdl.bas (SumV V)) (sumCS J₀) (k + 1) a.pos.le (sumSmLoop S).2.2 hχ κ) = 0 := fun hχ κ => mapL_cutL_zero hk1 (sndS V) hχ fun t => sndS_ker h0 κ t
  refine glue_capSum s₁ s₂ s (even_par_zero hk z) (isIso_antiOp (b := Mdl.bas (SumV V)) (k := k) (hδ := a.pos.le) (sumSmLoop S).2.2 a.pos hS (sumSmLoop S).2.1) (isIso_midF a.pos h) (sndS_anti hk a h hS h0) B₀
    (jN_sq (J₀ := iStr) hk1) (jN_sq hk) (cstJ_sq h0) (capOp_zero_jN hk) (fun q q' h1 h2 => cxRel_iff.1 (cxRel_anti hk a hS h0 (cxRel_iff.2 h1) h2)) n2 hm (fun q => ?_) (fun w => ?_) (fun q q' h1 h2 h3 => ?_) (fun w w' h1 h2 => ?_) (e₁ _) (e₂ o) e (em o)
  · rw [capTot_apply]
    change (mapL (k + 1) a.pos.le (sndS V) (_ + (_ + _)), mapL (k + 1) a.pos.le (sndS V) (_ + -_)) = _
    rw [map_add, map_add, cz, cz, map_add, map_neg, cz, neg_zero, add_zero, add_zero, add_zero]
    refine (mapL_mulB hk1 (sndS V) neckMatrix_rot R (q.2.2, reflE _ (k + 1) a.pos.le q.2.1)).trans ?_
    rw [mapL_reflE hk1]; rfl
  · refine (mapL_mulB hk (sndS V) neckMatrix_rot R (w.2, reflE' _ k a.pos.le w.1)).trans ?_
    rw [mapL_reflE' hk]; rfl
  · have r1 : CxRel hk1 q.2.1 q'.2.1 := cxRel_iff.2 h2
    have r2 : CxRel hk1 q.2.2 q'.2.2 := cxRel_iff.2 h3
    have r3 := CxRel.B (x := (q.2.2, reflE _ (k + 1) a.pos.le q.2.1)) (x' := (q'.2.2, reflE _ (k + 1) a.pos.le q'.2.1)) r2 r1.reflE R
    have r4 := CxRel.mulM neckMatrix_rot r3.1 r3.2
    have r5 : avP (avgL (J := sumCS J₀) (Mdl.bas (SumV V)) (k + 1) a.pos.le (sumSmLoop S).2.2) (B _ (k + 1) a.pos.le R (q'.2.2, reflE _ (k + 1) a.pos.le q'.2.1)) = cstJ h0 (avP (avgL (J := sumCS J₀) (Mdl.bas (SumV V)) (k + 1) a.pos.le (sumSmLoop S).2.2) (B _ (k + 1) a.pos.le R (q.2.2, reflE _ (k + 1) a.pos.le q.2.1))) :=
      (congrArg (fun w => (1 / 2 : ℝ) • w) (avgL_rel h0 (r3.1.add r3.2))).trans (map_smul (cstJ h0) _ _).symm
    rw [capTot_apply, capTot_apply]
    refine ⟨cxRel_iff.1 (r4.1.add ?_), cxRel_iff.1 (r4.2.add ?_), r5⟩
    · rw [r5, h1]; exact (CxRel.cutL h0 _ _).add (CxRel.cutL h0 _ _)
    · rw [r5]; exact (CxRel.cutL h0 _ _).neg
  · have r1 : CxRel hk w.1 w'.1 := cxRel_iff.2 h1
    have r2 : CxRel hk w.2 w'.2 := cxRel_iff.2 h2
    have r3 := CxRel.B (x := (w.2, reflE' _ k a.pos.le w.1)) (x' := (w'.2, reflE' _ k a.pos.le w'.1)) r2 r1.reflE' R
    have r4 := CxRel.mulM neckMatrix_rot r3.1 r3.2
    exact ⟨cxRel_iff.1 r4.1, cxRel_iff.1 r4.2⟩

end Main

end SFT.Orientation
