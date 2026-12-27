import SFT.Orientation.CapReverse
import SFT.Orientation.MatchConst
import SFT.Orientation.EndExchange

/-!
# The operator of an end on `ℂ ⊕ V`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8.

At an end of a map to `ℝ × Q` the linearized operator acts on `ℂ ⊕ V`: `ℂ` is spanned by `∂_a` and the Reeb vector field, `V` is the contact plane, and the loop is `0 ⊕ S`. The operator of the end is the direct sum of that of the loop `0` on `ℂ`, which is complex linear, and that of `S` on `V`.

* `Mdl.mapL L`: a linear map `L : V → V'` acting on functions.
* `sumSp`: `H^k(ℝ × S¹, ℂ ⊕ V) ≅ H^k(ℝ × S¹, ℂ) × H^k(ℝ × S¹, V)`; `capOp_sumSp`: the operator of `0 ⊕ S` is the direct sum.
* **`sumOr o`**: the orientation `o_ℂ ⊕ o` of the operator of `0 ⊕ S`, `o_ℂ` the complex orientation.
* **`rot_sumOr`**: the rotation of the marker acts on `sumOr o` as on `o`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Module Set Polyfold Topology SFT.Fredholm Polyfold.CylinderSobolev
open scoped ContDiff InnerProductSpace

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

/-! ## 1. Linear maps on the values -/

/-- A complex linear operator has even index. -/
theorem even_par_of_complex {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {T : FredholmOp E F} {JE : E →L[ℝ] E} {JF : F →L[ℝ] F}
    (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v) (hT : ∀ v, T.1 (JE v) = JF (T.1 v)) : Even (par T) := by
  have e : ∀ v, T.1 (ContinuousLinearEquiv.neg ℝ v) = ContinuousLinearEquiv.neg ℝ (T.1 v) := fun v => map_neg T.1 v
  have h1 := glue_complex_self (near_of_eq e) hJE hJF hT (fun v => (map_neg JE v).symm) (fun v => (map_neg JF v).symm) (cxOr hJE hJF hT)
  rw [glue_eq_conjOr _ e, conjOr_neg] at h1
  by_contra h
  refine sgn_one_ne (cxOr hJE hJF hT) (Eq.trans (sgn_congr ?_ _) h1)
  exact odd_one.add_odd (Nat.not_even_iff_odd.1 h)

section MapL

variable {V V' V'' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] [NormedAddCommGroup V''] [InnerProductSpace ℝ V''] [FiniteDimensional ℝ V'']
  {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

variable (k hd) in
/-- `u ↦ L ∘ u`. -/
def mapL (L : V →L[ℝ] V') : Mdl.Sp V k hd →L[ℝ] Mdl.Sp V' k hd :=
  ContinuousLinearMap.pi fun i => ∑ j, ⟪Mdl.bas V' i, L (Mdl.bas V j)⟫_ℝ • ContinuousLinearMap.proj j

theorem mapL_apply (L : V →L[ℝ] V') (u : Mdl.Sp V k hd) (i) : mapL k hd L u i = ∑ j, ⟪Mdl.bas V' i, L (Mdl.bas V j)⟫_ℝ • u j := by
  simp [mapL, sum_apply]

theorem val_mapL (hk : 2 ≤ k) (L : V →L[ℝ] V') (u : Mdl.Sp V k hd) (p : ℝ × ℝ) : Mdl.val hk (mapL k hd L u) p = L (Mdl.val hk u p) := by
  refine Mdl.ext_inner fun i => ?_
  rw [Mdl.inner_val, mapL_apply, Mdl.val_eq, map_sum, inner_sum]
  change evL hk p _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, inner_smul_right, smul_eq_mul, mul_comm]; rfl

theorem fderiv_val_mapL (hk : 2 ≤ k) (L : V →L[ℝ] V') (u : Mdl.Sp V (k + 1) hd) (p w : ℝ × ℝ) :
    fderiv ℝ (Mdl.val (show 2 ≤ k + 1 by omega) (mapL (k + 1) hd L u)) p w = L (fderiv ℝ (Mdl.val (show 2 ≤ k + 1 by omega) u) p w) := by
  have hv : DifferentiableAt ℝ (Mdl.val (show 2 ≤ k + 1 by omega) u) p := (Mdl.contDiff_val (by omega) u).differentiable one_ne_zero p
  rw [show Mdl.val (show 2 ≤ k + 1 by omega) (mapL (k + 1) hd L u) = fun q => L (Mdl.val (show 2 ≤ k + 1 by omega) u q) from funext (val_mapL _ L u)]
  have h1 : HasFDerivAt (fun q => L (Mdl.val (show 2 ≤ k + 1 by omega) u q)) (L ∘L fderiv ℝ (Mdl.val (show 2 ≤ k + 1 by omega) u) p) p := L.hasFDerivAt.comp p hv.hasFDerivAt
  rw [h1.fderiv]; rfl

/-- **Linear maps which commute with the complex structures and the loops commute with the operators.** -/
theorem capOp_mapL (hk : 2 ≤ k) {J : ComplexStr V} {J' : ComplexStr V'} {S : SmLoop V} {S' : SmLoop V'} {L : V →L[ℝ] V'} (hJ : ∀ v, L (J.J v) = J'.J (L v)) (hS : ∀ t v, L (S.1 t v) = S'.1 t (L v)) (u : Mdl.Sp V (k + 1) hd) :
    Mdl.capOp J' S' k hd (mapL (k + 1) hd L u) = mapL k hd L (Mdl.capOp J S k hd u) := Mdl.val_injective hk fun p => by
  rw [val_mapL, Mdl.val_capOp hk, Mdl.val_capOp hk, Mdl.capFn, Mdl.capFn, fderiv_val_mapL hk, fderiv_val_mapL hk, val_mapL, map_add, map_add, map_smul, hJ, hS]

theorem jN_mapL (hk : 2 ≤ k) {J : ComplexStr V} {J' : ComplexStr V'} {L : V →L[ℝ] V'} (hJ : ∀ v, L (J.J v) = J'.J (L v)) (u : Mdl.Sp V k hd) : jN J' k hd (mapL k hd L u) = mapL k hd L (jN J k hd u) := Mdl.val_injective hk fun p => by
  rw [val_mapL, val_jN, val_jN, val_mapL, hJ]

theorem rtE_mapL (L : V →L[ℝ] V') (ϑ : ℝ) (u : Mdl.Sp V k hd) : rtE (finrank ℝ V') k hd ϑ (mapL k hd L u) = mapL k hd L (rtE (finrank ℝ V) k hd ϑ u) := funext fun i => by
  rw [rtE_apply, mapL_apply, mapL_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul]; rfl

end MapL

/-! ## 2. The direct sum -/

section Sum

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {d : ℝ} {hd : 0 ≤ d} {J₀ : ComplexStr V} {S : SmLoop V}

variable (V) in
def fstS : SumV V →L[ℝ] ℂ := ContinuousLinearMap.fst ℝ ℂ V ∘L (Fredholm.sumE V : SumV V →L[ℝ] ℂ × V)
variable (V) in
def sndS : SumV V →L[ℝ] V := ContinuousLinearMap.snd ℝ ℂ V ∘L (Fredholm.sumE V : SumV V →L[ℝ] ℂ × V)
variable (V) in
def inlS : ℂ →L[ℝ] SumV V := ((Fredholm.sumE V).symm : ℂ × V →L[ℝ] SumV V) ∘L ContinuousLinearMap.inl ℝ ℂ V
variable (V) in
def inrS : V →L[ℝ] SumV V := ((Fredholm.sumE V).symm : ℂ × V →L[ℝ] SumV V) ∘L ContinuousLinearMap.inr ℝ ℂ V

theorem fstS_add (z : ℂ) (v : V) : fstS V (inlS V z + inrS V v) = z := by simp [fstS, inlS, inrS]
theorem sndS_add (z : ℂ) (v : V) : sndS V (inlS V z + inrS V v) = v := by simp [sndS, inlS, inrS]
theorem inlS_fstS (w : SumV V) : inlS V (fstS V w) + inrS V (sndS V w) = w := by
  apply sumV_ext <;> simp [fstS, sndS, inlS, inrS]

variable (V) in
/-- **`H^k(ℝ × S¹, ℂ ⊕ V) ≅ H^k(ℝ × S¹, ℂ) × H^k(ℝ × S¹, V)`.** -/
def sumSp (hk : 2 ≤ k) (hd : 0 ≤ d) : Mdl.Sp (SumV V) k hd ≃L[ℝ] Mdl.Sp ℂ k hd × Mdl.Sp V k hd :=
  ContinuousLinearEquiv.equivOfInverse ((mapL k hd (fstS V)).prod (mapL k hd (sndS V))) (mapL k hd (inlS V) ∘L ContinuousLinearMap.fst ℝ _ _ + mapL k hd (inrS V) ∘L ContinuousLinearMap.snd ℝ _ _)
    (fun u => Mdl.val_injective hk fun p => by
      change Mdl.valL hk p (mapL k hd (inlS V) (mapL k hd (fstS V) u) + mapL k hd (inrS V) (mapL k hd (sndS V) u)) = _
      rw [map_add]
      change Mdl.val hk _ p + Mdl.val hk _ p = _
      rw [val_mapL, val_mapL, val_mapL, val_mapL, inlS_fstS])
    fun q => by
      have e : ∀ p, Mdl.val hk (mapL k hd (inlS V) q.1 + mapL k hd (inrS V) q.2) p = inlS V (Mdl.val hk q.1 p) + inrS V (Mdl.val hk q.2 p) := fun p => by
        rw [← val_mapL, ← val_mapL]; exact map_add (Mdl.valL hk p) _ _
      refine Prod.ext (Mdl.val_injective hk fun p => ?_) (Mdl.val_injective hk fun p => ?_)
      · change Mdl.val hk (mapL k hd (fstS V) (mapL k hd (inlS V) q.1 + mapL k hd (inrS V) q.2)) p = _
        rw [val_mapL, e, fstS_add]
      · change Mdl.val hk (mapL k hd (sndS V) (mapL k hd (inlS V) q.1 + mapL k hd (inrS V) q.2)) p = _
        rw [val_mapL, e, sndS_add]

theorem sumSp_apply (hk : 2 ≤ k) (u : Mdl.Sp (SumV V) k hd) : sumSp V hk hd u = (mapL k hd (fstS V) u, mapL k hd (sndS V) u) := rfl

theorem fstS_J (w : SumV V) : fstS V ((sumCS J₀).J w) = iStr.J (fstS V w) := congrArg Prod.fst (sumE_sumMap iStr.J J₀.J w)
theorem sndS_J (w : SumV V) : sndS V ((sumCS J₀).J w) = J₀.J (sndS V w) := congrArg Prod.snd (sumE_sumMap iStr.J J₀.J w)
theorem fstS_S (t : S¹) (w : SumV V) : fstS V ((sumSmLoop S).1 t w) = (Mdl.zeroLoop ℂ).1 t (fstS V w) := congrArg Prod.fst (sumE_sumS (S := S.1) t w)
theorem sndS_S (t : S¹) (w : SumV V) : sndS V ((sumSmLoop S).1 t w) = S.1 t (sndS V w) := congrArg Prod.snd (sumE_sumS (S := S.1) t w)

/-- **The operator of `0 ⊕ S` is the direct sum of those of `0` and `S`.** -/
theorem capOp_sumSp (hk : 2 ≤ k) (z : CapGap iStr (Mdl.zeroLoop ℂ) d) (a : CapGap J₀ S d) (a' : CapGap (sumCS J₀) (sumSmLoop S) d) (u : Mdl.Sp (SumV V) (k + 1) a'.pos.le) :
    (prodOp (capF z k) (capF a k)).1 (sumSp V (show 2 ≤ k + 1 by omega) a'.pos.le u) = sumSp V hk a'.pos.le ((capF a' k).1 u) :=
  Prod.ext (capOp_mapL hk fstS_J fstS_S u) (capOp_mapL hk sndS_J sndS_S u)

theorem capOp_sumSp_symm (hk : 2 ≤ k) (z : CapGap iStr (Mdl.zeroLoop ℂ) d) (a : CapGap J₀ S d) (a' : CapGap (sumCS J₀) (sumSmLoop S) d) (q) :
    (capF a' k).1 ((sumSp V (show 2 ≤ k + 1 by omega) a'.pos.le).symm q) = (sumSp V hk a'.pos.le).symm ((prodOp (capF z k) (capF a k)).1 q) := by
  rw [ContinuousLinearEquiv.eq_symm_apply, ← capOp_sumSp hk z a a', ContinuousLinearEquiv.apply_symm_apply]

/-- The gap of `0 ⊕ S`. -/
theorem CapGap.sum (h0 : 0 < d) (hd : d < 2 * Real.pi) (h : ∀ μ ∈ specSet (Fredholm.asymOp J₀ S.1), d < |μ|) : CapGap (sumCS J₀) (sumSmLoop S) d := by
  have hf := finite_specSet (J := J₀) (B := jLoop J₀ S.1) (isSymmLoop_jLoop S.2.1) (2 * Real.pi)
  have e1 : ∀ᶠ Δ in 𝓝[>] d, ∀ μ ∈ specSet (Fredholm.asymOp J₀ S.1) ∩ Icc (-(2 * Real.pi)) (2 * Real.pi), Δ < |μ| :=
    (hf.eventually_all).2 fun μ hμ => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (h μ hμ.1))
  have e2 : ∀ᶠ Δ in 𝓝[>] d, Δ < 2 * Real.pi := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hd)
  obtain ⟨Δ, h2, h3, h4⟩ := (e1.and (e2.and self_mem_nhdsWithin)).exists
  have h5 : ∀ μ ∈ specSet (Fredholm.asymOp J₀ S.1), Δ < |μ| := fun μ hμ => by
    by_cases hm : |μ| ≤ 2 * Real.pi
    · exact h2 μ ⟨hμ, abs_le.1 hm⟩
    · linarith
  refine ⟨h0, Δ, h4, h3.le, fun μ hμ hm => hm.2.ne (SFT.Fredholm.spec_sum h3 h5 μ hμ ?_)⟩
  rw [abs_of_neg hm.2]; linarith [hm.1]

/-- **The orientation `o_ℂ ⊕ o`** of the operator of `0 ⊕ S`. -/
def sumOr (hk : 2 ≤ k) (a : CapGap J₀ S d) (a' : CapGap (sumCS J₀) (sumSmLoop S) d) (o : Or (capF a k)) : Or (capF a' k) :=
  conjOr _ _ (capOp_sumSp_symm hk (capGap_zero a.pos a.lt) a a') (sumRay (zeroOr hk (capGap_zero a.pos a.lt)) o)

theorem sumOr_sgn (hk : 2 ≤ k) (a : CapGap J₀ S d) (a' : CapGap (sumCS J₀) (sumSmLoop S) d) (n : ℕ) (o : Or (capF a k)) : sumOr hk a a' (sgn n o) = sgn n (sumOr hk a a' o) := by
  rw [sumOr, sumRay_sgn_right]; exact map_sgn (conjOr_injective _ _ _) n _

theorem even_par_zero (hk : 2 ≤ k) (z : CapGap J₀ (Mdl.zeroLoop V) d) : Even (par (capF z k)) :=
  even_par_of_complex (jN_sq (J₀ := J₀) (show 2 ≤ k + 1 by omega)) (jN_sq hk) (capOp_zero_jN hk)

theorem jN_eq_mapL (hk : 2 ≤ k) (u : Mdl.Sp V k hd) : jN J₀ k hd u = mapL k hd J₀.J u := Mdl.val_injective hk fun p => by rw [val_jN, val_mapL]

/-- The operators of `0 ⊕ S` and of `S` have the same parity. -/
theorem par_sum_capF (hk : 2 ≤ k) (a : CapGap J₀ S d) (a' : CapGap (sumCS J₀) (sumSmLoop S) d) : Even (par (capF a' k) + par (capF a k)) := by
  have h1 := Near.even_par (near_of_eq (capOp_sumSp_symm hk (capGap_zero a.pos a.lt) a a'))
  rw [par_sum] at h1
  have h2 := even_par_zero hk (capGap_zero (J₀ := iStr) a.pos a.lt)
  rw [Nat.even_iff] at *; omega

/-- **The rotation of the marker acts on `o_ℂ ⊕ o` as on `o`.** -/
theorem rot_sumOr (hk : 2 ≤ k) (a : CapGap J₀ S d) (a' : CapGap (sumCS J₀) (sumSmLoop S) d) {ϑ : ℝ} (h : ∀ u, (capF a k).1 (rtE _ (k + 1) a.pos.le ϑ u) = rtE _ k a.pos.le ϑ ((capF a k).1 u))
    (h' : ∀ u, (capF a' k).1 (rtE _ (k + 1) a'.pos.le ϑ u) = rtE _ k a'.pos.le ϑ ((capF a' k).1 u)) (o : Or (capF a k)) : conjOr _ _ h' (sumOr hk a a' o) = sumOr hk a a' (conjOr _ _ h o) := by
  have z := capGap_zero (J₀ := iStr) a.pos a.lt
  have hk1 : 2 ≤ k + 1 := by omega
  have c := capOp_sumSp_symm hk z a a'
  -- the rotation on the first summand
  have e : ∀ {m : ℕ} (hm : 2 ≤ m) (w : Mdl.Sp ℂ m a.pos.le), mapL m a.pos.le (fstS V) (mapL m a.pos.le (inlS V) w) = w := fun hm w => Mdl.val_injective hm fun p => by
    rw [val_mapL, val_mapL]; have := fstS_add (V := V) (Mdl.val hm w p) 0; rwa [map_zero, add_zero] at this
  have g : ∀ u, (capF z k).1 (rtE _ (k + 1) z.pos.le ϑ u) = rtE _ k z.pos.le ϑ ((capF z k).1 u) := fun w => by
    have h1 := h' (mapL (k + 1) a.pos.le (inlS V) w)
    have h2 := capOp_mapL hk (hd := a.pos.le) (fstS_J (J₀ := J₀)) (fstS_S (S := S)) (rtE _ (k + 1) a.pos.le ϑ (mapL (k + 1) a.pos.le (inlS V) w))
    have h3 := capOp_mapL hk (hd := a.pos.le) (fstS_J (J₀ := J₀)) (fstS_S (S := S)) (mapL (k + 1) a.pos.le (inlS V) w)
    rw [e hk1] at h3
    rw [← rtE_mapL, e hk1] at h2
    exact h2.trans ((congrArg (mapL k a.pos.le (fstS V)) h1).trans ((rtE_mapL _ ϑ _).symm.trans (congrArg (rtE _ k a.pos.le ϑ) h3.symm)))
  have n0 := near_of_eq c
  have n1 := near_of_eq h'
  have n2 := near_of_eq h
  have n3 := near_of_eq g
  have h1 : glue n3 (zeroOr hk z) = zeroOr hk z := by
    refine glue_complex_self n3 (jN_sq (J₀ := iStr) hk1) (jN_sq hk) (capOp_zero_jN hk) (fun v => ?_) (fun v => ?_) _
    · rw [jN_eq_mapL hk1, jN_eq_mapL hk1]; exact rtE_mapL _ _ _
    · rw [jN_eq_mapL hk, jN_eq_mapL hk]; exact rtE_mapL _ _ _
  have m := n3.sum n2
  have key : glue (n0.trans n1) (sumRay (zeroOr hk z) o) = glue (m.trans n0) (sumRay (zeroOr hk z) o) := by
    have c' : ∀ {j : ℕ} (hj : 2 ≤ j) (q : Mdl.Sp ℂ j a.pos.le × Mdl.Sp V j a.pos.le), rtE _ j a.pos.le ϑ ((sumSp V hj a.pos.le).symm q) = (sumSp V hj a.pos.le).symm (rtE _ j a.pos.le ϑ q.1, rtE _ j a.pos.le ϑ q.2) := fun hj q => by
      change rtE _ _ _ ϑ (mapL _ a.pos.le (inlS V) q.1 + mapL _ a.pos.le (inrS V) q.2) = mapL _ a.pos.le (inlS V) _ + mapL _ a.pos.le (inrS V) _
      exact (map_add _ _ _).trans (congrArg₂ (· + ·) (rtE_mapL _ ϑ _) (rtE_mapL _ ϑ _))
    exact glue_congr _ _ (fun q => c' hk1 q) (fun q => c' hk q) _
  rw [← glue_glue n0 n1, ← glue_glue m n0, glue_sum n3 n2 m, h1, glue_eq_conjOr _ h', glue_eq_conjOr _ c, glue_eq_conjOr _ c, glue_eq_conjOr _ h] at key
  exact key

end Sum

end SFT.Orientation
