import SFT.Orientation.NeckCapV
import SFT.Orientation.NeckCapBlock
import SFT.Orientation.ConstExample

/-!
# The gluing maps on a cylinder and linear maps of the values

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15; the gluing map is that of Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §2.4.

* `mapL_cutN`, `mapL_shN`, `mapL_reflE`, `mapL_mulB`, `mapL_dS`: the maps of the gluing commute with a linear map of the values.
* `cstJ`: the complex structure on the constants of `0 ⊕ S`.
* `CxRel`: two functions with values in `ℂ ⊕ V` whose first components differ by the factor `i`; **`avgL_rel`**: then the mean values differ by the factor `i`.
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

/-! ## 1. Linear maps of the values -/

section MapL

variable {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) (L : V →L[ℝ] V')

include hk

theorem val_reflE (u : Mdl.Sp V k hd) (p : ℝ × ℝ) : Mdl.val hk (reflE _ k hd u) p = Mdl.val hk u (-p) := Mdl.ext_inner fun i => by
  rw [Mdl.inner_val, Mdl.inner_val, reflE_apply', evC_reflH hk]

theorem val_reflE' (u : Mdl.Sp V k hd) (p : ℝ × ℝ) : Mdl.val hk (reflE' _ k hd u) p = -Mdl.val hk u (-p) :=
  (map_neg (Mdl.valL hk p) (reflE _ k hd u)).trans (congrArg _ (val_reflE hk u p))

theorem val_mulM' {ρ θ : ℝ → ℝ} (h : NeckMatrix ρ θ) (y : P (finrank ℝ V) k hd) (p : ℝ × ℝ) : Mdl.val hk (mulM _ k hd h y).1 p = mC ρ θ 1 p.1 • Mdl.val hk y.1 p + mS ρ θ 1 p.1 • Mdl.val hk y.2 p ∧
    Mdl.val hk (mulM _ k hd h y).2 p = mC ρ θ 1 p.1 • Mdl.val hk y.2 p - mS ρ θ 1 p.1 • Mdl.val hk y.1 p := by
  rw [mulM_apply, matL_apply]
  exact ⟨(map_add (Mdl.valL hk p) _ _).trans (congrArg₂ (· + ·) (val_cutN hk _ _ p) (val_cutN hk _ _ p)), (map_sub (Mdl.valL hk p) _ _).trans (congrArg₂ (· - ·) (val_cutN hk _ _ p) (val_cutN hk _ _ p))⟩

theorem mapL_cutN {χ : ℝ → ℝ} (hχ : ∀ l, Mult l χ) (u : Mdl.Sp V k hd) : mapL k hd L (cutN _ k hd χ hχ u) = cutN _ k hd χ hχ (mapL k hd L u) := Mdl.val_injective hk fun p => by
  rw [val_mapL, val_cutN, val_cutN, val_mapL, map_smul]

theorem mapL_shN (c : ℝ) (u : Mdl.Sp V k hd) : mapL k hd L (shN _ k hd c u) = shN _ k hd c (mapL k hd L u) := Mdl.val_injective hk fun p => by
  rw [val_mapL, val_shN, val_shN, val_mapL]

theorem mapL_reflE (u : Mdl.Sp V k hd) : mapL k hd L (reflE _ k hd u) = reflE _ k hd (mapL k hd L u) := Mdl.val_injective hk fun p => by
  rw [val_mapL, val_reflE, val_reflE, val_mapL]

theorem mapL_reflE' (u : Mdl.Sp V k hd) : mapL k hd L (reflE' _ k hd u) = reflE' _ k hd (mapL k hd L u) := Mdl.val_injective hk fun p => by
  rw [val_mapL, val_reflE', val_reflE', val_mapL, map_neg]

/-- **The matrix of cut-off functions and the shifts commute with linear maps of the values.** -/
theorem mapL_mulB {ρ θ : ℝ → ℝ} (h : NeckMatrix ρ θ) (R : ℝ) (u : P (finrank ℝ V) k hd) :
    (mapL k hd L (mulM _ k hd h (B _ k hd R u)).1, mapL k hd L (mulM _ k hd h (B _ k hd R u)).2) = mulM _ k hd h (B _ k hd R (mapL k hd L u.1, mapL k hd L u.2)) := by
  refine Prod.ext (Mdl.val_injective hk fun p => ?_) (Mdl.val_injective hk fun p => ?_)
  · change Mdl.val hk (mapL k hd L _) p = _
    rw [val_mapL, (val_mulM' hk h _ p).1, (val_mulM' hk h _ p).1, map_add, map_smul, map_smul, ← val_mapL hk L, ← val_mapL hk L, B_apply, B_apply, mapL_shN hk, mapL_shN hk]
  · change Mdl.val hk (mapL k hd L _) p = _
    rw [val_mapL, (val_mulM' hk h _ p).2, (val_mulM' hk h _ p).2, map_sub, map_smul, map_smul, ← val_mapL hk L, ← val_mapL hk L, B_apply, B_apply, mapL_shN hk, mapL_shN hk]

theorem mapL_cutL {J : ComplexStr V} {J' : ComplexStr V'} {S : SmLoop V} {S' : SmLoop V'} {χ : ℝ → ℝ} (hχ : IsTest1 χ) {a : kerLoops J S.1} {a' : kerLoops J' S'.1} (e : ∀ t, a'.1 t = L (a.1 t)) :
    mapL k hd L (cutL (Mdl.bas V) J k hd S.2.2 hχ a) = cutL (Mdl.bas V') J' k hd S'.2.2 hχ a' := Mdl.val_injective hk fun p => by
  rw [val_mapL, Filler.val_cutL', Filler.val_cutL', map_smul, e]

theorem mapL_cutL_zero {J : ComplexStr V} {S : SmLoop V} {χ : ℝ → ℝ} (hχ : IsTest1 χ) {a : kerLoops J S.1} (e : ∀ t, L (a.1 t) = 0) :
    mapL k hd L (cutL (Mdl.bas V) J k hd S.2.2 hχ a) = 0 := Mdl.val_injective hk fun p => by
  rw [val_mapL, Filler.val_cutL', map_smul, e, smul_zero]; exact (map_zero (Mdl.valL hk p)).symm

/-- The values of `∂_s + J ∂_t + S`. -/
theorem val_dS (J : ComplexStr V) (S : SmLoop V) (u : Mdl.Sp V (k + 1) hd) (p : ℝ × ℝ) :
    Mdl.val hk (dOp k hd (matJ (Mdl.bas V) J) (matS (Mdl.bas V) S.1) (isCoef_matS S.2.2) u) p =
      fderiv ℝ (Mdl.val (show 2 ≤ k + 1 by omega) u) p (1, 0) + J.J (fderiv ℝ (Mdl.val (show 2 ≤ k + 1 by omega) u) p (0, 1)) + S.1 (p.2 : S¹) (Mdl.val (show 2 ≤ k + 1 by omega) u p) := by
  refine Mdl.ext_inner fun i => ?_
  rw [Mdl.inner_val, dOp_apply, tOp_apply, Mdl.evC_add, Mdl.evC_sum, (SFT.evC_deriv hk (u i) p).1]
  simp only [Mdl.evC_add, Mdl.evC_smul, Mdl.evC_mulF, Mdl.evC_lowH, (SFT.evC_deriv hk _ p).2]
  rw [inner_add_right, inner_add_right, Mdl.inner_clm J.J, Mdl.inner_clm (S.1 (p.2 : S¹)), Mdl.inner_fderiv_val (by omega), add_assoc, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  rw [Mdl.inner_fderiv_val (by omega), Mdl.inner_val, matJ, matS]

theorem mapL_dS {J : ComplexStr V} {J' : ComplexStr V'} {S : SmLoop V} {S' : SmLoop V'} {L : V →L[ℝ] V'} (hJ : ∀ v, L (J.J v) = J'.J (L v)) (hS : ∀ t v, L (S.1 t v) = S'.1 t (L v)) (u : Mdl.Sp V (k + 1) hd) :
    dOp k hd (matJ (Mdl.bas V') J') (matS (Mdl.bas V') S'.1) (isCoef_matS S'.2.2) (mapL (k + 1) hd L u) = mapL k hd L (dOp k hd (matJ (Mdl.bas V) J) (matS (Mdl.bas V) S.1) (isCoef_matS S.2.2) u) := Mdl.val_injective hk fun p => by
  rw [val_mapL, val_dS hk, val_dS hk, fderiv_val_mapL hk, fderiv_val_mapL hk, val_mapL, map_add, map_add, hJ, hS]

end MapL

/-! ## 2. The constants -/

section Cst

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V} {S : SmLoop V}

theorem exists_cst (h0 : (0 : ℝ) ∉ specSet (Fredholm.asymOp J₀ S.1)) (a : kerLoops (sumCS J₀) (sumSmLoop S).1) : ∃ z : ℂ, a.1 = cstLoop V z := eq_cstLoop h0 a.2

theorem fstS_cstLoop (z : ℂ) (t : S¹) : fstS V (cstLoop V z t) = z := congrArg Prod.fst (sumE_cstLoop (F := V) z t)
theorem sndS_cstLoop (z : ℂ) (t : S¹) : sndS V (cstLoop V z t) = 0 := congrArg Prod.snd (sumE_cstLoop (F := V) z t)

theorem sndS_ker (h0 : (0 : ℝ) ∉ specSet (Fredholm.asymOp J₀ S.1)) (a : kerLoops (sumCS J₀) (sumSmLoop S).1) (t : S¹) : sndS V (a.1 t) = 0 := by
  obtain ⟨z, hz⟩ := exists_cst h0 a
  rw [hz, sndS_cstLoop]

/-- **The complex structure on the constants** `(z, 0)`. -/
def cstJ₀ (h0 : (0 : ℝ) ∉ specSet (Fredholm.asymOp J₀ S.1)) : kerLoops (sumCS J₀) (sumSmLoop S).1 →ₗ[ℝ] kerLoops (sumCS J₀) (sumSmLoop S).1 where
  toFun a := ⟨⟨fun t => (sumCS J₀).J (a.1 t), (sumCS J₀).J.continuous.comp a.1.continuous⟩, by
    obtain ⟨z, hz⟩ := exists_cst h0 a
    have e : (⟨fun t => (sumCS J₀).J (a.1 t), (sumCS J₀).J.continuous.comp a.1.continuous⟩ : C(S¹, SumV V)) = cstLoop V (iStr.J z) := ContinuousMap.ext fun t => by
      refine (Fredholm.sumE V).injective (Prod.ext ?_ ?_)
      · refine (fstS_J (J₀ := J₀) (a.1 t)).trans ?_
        rw [hz, fstS_cstLoop]; exact (fstS_cstLoop (V := V) _ t).symm
      · refine (sndS_J (J₀ := J₀) (a.1 t)).trans ?_
        rw [hz, sndS_cstLoop, map_zero]; exact (sndS_cstLoop (V := V) (iStr.J z) t).symm
    rw [e]; exact cstLoop_mem _⟩
  map_add' a a' := Subtype.ext (ContinuousMap.ext fun t => map_add (sumCS J₀).J (a.1 t) (a'.1 t))
  map_smul' c a := Subtype.ext (ContinuousMap.ext fun t => map_smul (sumCS J₀).J c (a.1 t))

variable [FiniteDimensional ℝ (kerLoops (sumCS J₀) (sumSmLoop S).1)] (h0 : (0 : ℝ) ∉ specSet (Fredholm.asymOp J₀ S.1))

/-- The complex structure on the constants, as a continuous map. -/
def cstJ : kerLoops (sumCS J₀) (sumSmLoop S).1 →L[ℝ] kerLoops (sumCS J₀) (sumSmLoop S).1 := LinearMap.toContinuousLinearMap (cstJ₀ h0)

theorem cstJ_apply (a : kerLoops (sumCS J₀) (sumSmLoop S).1) (t : S¹) : (cstJ h0 a).1 t = (sumCS J₀).J (a.1 t) := rfl

theorem cstJ_sq (a : kerLoops (sumCS J₀) (sumSmLoop S).1) : cstJ h0 (cstJ h0 a) = -a := Subtype.ext (ContinuousMap.ext fun t => (sumCS J₀).sq (a.1 t))

end Cst

/-! ## 3. The complex part -/

section Rel

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V} {S : SmLoop V} {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- The first component of `u'` is `i` times the first component of `u`. -/
def CxRel (hk : 2 ≤ k) (u u' : Mdl.Sp (SumV V) k hd) : Prop := ∀ p, fstS V (Mdl.val hk u' p) = iStr.J (fstS V (Mdl.val hk u p))

variable {hk : 2 ≤ k} {u u' v v' : Mdl.Sp (SumV V) k hd}

theorem cxRel_iff : CxRel hk u u' ↔ (sumSp V hk hd u').1 = jN iStr k hd (sumSp V hk hd u).1 := by
  constructor
  · refine fun h => Mdl.val_injective hk fun p => ?_
    rw [val_jN]
    change Mdl.val hk (mapL k hd (fstS V) u') p = iStr.J (Mdl.val hk (mapL k hd (fstS V) u) p)
    rw [val_mapL, val_mapL, h]
  · intro h p
    have h1 := congrArg (fun w => Mdl.val hk w p) h
    change Mdl.val hk (mapL k hd (fstS V) u') p = Mdl.val hk (jN iStr k hd (mapL k hd (fstS V) u)) p at h1
    rwa [val_jN, val_mapL, val_mapL] at h1

theorem CxRel.add (h : CxRel hk u u') (h' : CxRel hk v v') : CxRel hk (u + v) (u' + v') := fun p => by
  change fstS V (Mdl.valL hk p (u' + v')) = iStr.J (fstS V (Mdl.valL hk p (u + v)))
  rw [map_add, map_add, map_add, map_add, map_add]; exact congrArg₂ (· + ·) (h p) (h' p)

theorem CxRel.neg (h : CxRel hk u u') : CxRel hk (-u) (-u') := fun p => by
  change fstS V (Mdl.valL hk p (-u')) = iStr.J (fstS V (Mdl.valL hk p (-u)))
  rw [map_neg, map_neg, map_neg, map_neg, map_neg]; exact congrArg _ (h p)

theorem CxRel.shN (h : CxRel hk u u') (c : ℝ) : CxRel hk (shN _ k hd c u) (shN _ k hd c u') := fun p => by rw [val_shN, val_shN]; exact h _

theorem CxRel.reflE (h : CxRel hk u u') : CxRel hk (reflE _ k hd u) (reflE _ k hd u') := fun p => by rw [val_reflE, val_reflE]; exact h _

theorem CxRel.reflE' (h : CxRel hk u u') : CxRel hk (reflE' _ k hd u) (reflE' _ k hd u') := fun p => by rw [val_reflE', val_reflE', map_neg, map_neg, map_neg, h]

theorem CxRel.B {x x' : P (finrank ℝ (SumV V)) k hd} (h1 : CxRel hk x.1 x'.1) (h2 : CxRel hk x.2 x'.2) (R : ℝ) : CxRel hk (B _ k hd R x).1 (B _ k hd R x').1 ∧ CxRel hk (B _ k hd R x).2 (B _ k hd R x').2 := ⟨h1.shN _, h2.shN _⟩

theorem CxRel.mulM {ρ θ : ℝ → ℝ} (h : NeckMatrix ρ θ) {x x' : P (finrank ℝ (SumV V)) k hd} (h1 : CxRel hk x.1 x'.1) (h2 : CxRel hk x.2 x'.2) : CxRel hk (mulM _ k hd h x).1 (mulM _ k hd h x').1 ∧ CxRel hk (mulM _ k hd h x).2 (mulM _ k hd h x').2 :=
  ⟨fun p => by rw [(val_mulM' hk h _ p).1, (val_mulM' hk h _ p).1]; simp only [map_add, map_smul, h1 p, h2 p],
    fun p => by rw [(val_mulM' hk h _ p).2, (val_mulM' hk h _ p).2]; simp only [map_sub, map_smul, h1 p, h2 p]⟩

theorem CxRel.dS {w w' : Mdl.Sp (SumV V) (k + 1) hd} (h : CxRel (show 2 ≤ k + 1 by omega) w w') :
    CxRel hk (dOp k hd (matJ (Mdl.bas (SumV V)) (sumCS J₀)) (matS (Mdl.bas (SumV V)) (sumSmLoop S).1) (isCoef_matS (sumSmLoop S).2.2) w) (dOp k hd (matJ (Mdl.bas (SumV V)) (sumCS J₀)) (matS (Mdl.bas (SumV V)) (sumSmLoop S).1) (isCoef_matS (sumSmLoop S).2.2) w') := by
  have e1 : mapL (k + 1) hd (fstS V) w' = mapL (k + 1) hd (iStr.J ∘L fstS V) w := Mdl.val_injective (by omega) fun p => by rw [val_mapL, val_mapL]; exact h p
  intro p
  rw [← val_mapL hk, ← mapL_dS hk fstS_J fstS_S, e1, mapL_dS hk (J' := iStr) (S' := Mdl.zeroLoop ℂ) (J := sumCS J₀) (S := sumSmLoop S) (L := iStr.J ∘L fstS V) (fun v => congrArg iStr.J (fstS_J v)) (fun t v => ?_), val_mapL]
  · rfl
  · change iStr.J (fstS V ((sumSmLoop S).1 t v)) = _
    rw [fstS_S]; exact map_zero _

variable [FiniteDimensional ℝ (kerLoops (sumCS J₀) (sumSmLoop S).1)] (h0 : (0 : ℝ) ∉ specSet (Fredholm.asymOp J₀ S.1))

theorem CxRel.cutL {χ : ℝ → ℝ} (hχ : IsTest1 χ) (a : kerLoops (sumCS J₀) (sumSmLoop S).1) : CxRel hk (cutL (Mdl.bas (SumV V)) (sumCS J₀) k hd (sumSmLoop S).2.2 hχ a) (cutL (Mdl.bas (SumV V)) (sumCS J₀) k hd (sumSmLoop S).2.2 hχ (cstJ h0 a)) := fun p => by
  rw [Filler.val_cutL', Filler.val_cutL', cstJ_apply, map_smul, map_smul, map_smul, fstS_J]

end Rel

/-! ## 4. The mean value -/

section Mean

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {J : ComplexStr W} {S' : SmLoop W} {k : ℕ} {d : ℝ} {hd : 0 ≤ d}

/-- The pairing with the constants and the adjoint maps. -/
theorem lA_mapL [FiniteDimensional ℝ (kerLoops J S'.1)] (hk : 2 ≤ k) {L M : W →L[ℝ] W} (h : ∀ v w, ⟪L v, w⟫ = ⟪v, M w⟫) {a a' : kerLoops J S'.1} (e : ∀ t, a'.1 t = M (a.1 t)) (u : Mdl.Sp W k hd) :
    lA (Mdl.bas W) J k hd S'.2.2 (mapL k hd L u) a = lA (Mdl.bas W) J k hd S'.2.2 u a' := by
  have d1 : ∀ (u : Mdl.Sp W k hd) (a : kerLoops J S'.1), lA (Mdl.bas W) J k hd S'.2.2 u a = ∑ i, ⟪valCLM k hd (u i), valCLM k hd (cutL (Mdl.bas W) J k hd S'.2.2 test_wA a i)⟫ := fun u a => by
    change (∑ i, _ : Module.Dual ℝ (kerLoops J S'.1)) a = _
    rw [LinearMap.sum_apply]; rfl
  have d2 : ∀ j, cutL (Mdl.bas W) J k hd S'.2.2 test_wA a' j = ∑ i, ⟪Mdl.bas W j, M (Mdl.bas W i)⟫ • cutL (Mdl.bas W) J k hd S'.2.2 test_wA a i := fun j => by
    rw [← mapL_cutL hk M test_wA e, mapL_apply]
  rw [d1, d1]
  simp only [d2, mapL_apply, map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← h, real_inner_comm]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V} {S : SmLoop V} [FiniteDimensional ℝ (kerLoops (sumCS J₀) (sumSmLoop S).1)] (h0 : (0 : ℝ) ∉ specSet (Fredholm.asymOp J₀ S.1)) {hk : 2 ≤ k}

theorem lA_rel {u u' : Mdl.Sp (SumV V) k hd} (h : CxRel hk u u') (a : kerLoops (sumCS J₀) (sumSmLoop S).1) :
    lA (Mdl.bas (SumV V)) (sumCS J₀) k hd (sumSmLoop S).2.2 u' a = -lA (Mdl.bas (SumV V)) (sumCS J₀) k hd (sumSmLoop S).2.2 u (cstJ h0 a) := by
  let Q : SumV V →L[ℝ] SumV V := inlS V ∘L fstS V
  have q0 : ∀ v w : SumV V, ⟪v, w⟫ = ⟪fstS V v, fstS V w⟫ + ⟪sndS V v, sndS V w⟫ := fun v w => inner_sumV v w
  have q1 : ∀ z, fstS V (inlS V z) = z := fun z => by simp [fstS, inlS]
  have q2 : ∀ z, sndS V (inlS V z) = 0 := fun z => by simp [sndS, inlS]
  have hQ : ∀ v w, ⟪Q v, w⟫ = ⟪v, Q w⟫ := fun v w => by
    rw [q0, q0]
    change ⟪fstS V (inlS V (fstS V v)), _⟫ + ⟪sndS V (inlS V (fstS V v)), _⟫ = ⟪_, fstS V (inlS V (fstS V w))⟫ + ⟪_, sndS V (inlS V (fstS V w))⟫
    rw [q1, q1, q2, q2, inner_zero_left, inner_zero_right]
  have hJ : ∀ v w : SumV V, ⟪(sumCS J₀).J v, w⟫ = -⟪v, (sumCS J₀).J w⟫ := fun v w => by
    have h1 := (sumCS J₀).isom v ((sumCS J₀).J w)
    rw [(sumCS J₀).sq, inner_neg_right] at h1
    linarith
  have hc : ∀ a : kerLoops (sumCS J₀) (sumSmLoop S).1, ∀ t, a.1 t = Q (a.1 t) := fun a t => by
    refine (Fredholm.sumE V).injective (Prod.ext (q1 (fstS V (a.1 t))).symm ?_)
    exact (sndS_ker h0 a t).trans (q2 (fstS V (a.1 t))).symm
  have e1 : mapL k hd Q u' = mapL k hd ((sumCS J₀).J ∘L Q) u := Mdl.val_injective hk fun p => by
    rw [val_mapL, val_mapL]
    refine (Fredholm.sumE V).injective (Prod.ext ?_ ?_)
    · refine (q1 _).trans ((h p).trans ?_)
      exact ((fstS_J (J₀ := J₀) (Q (Mdl.val hk u p))).trans (congrArg iStr.J (q1 _))).symm
    · refine (q2 (fstS V (Mdl.val hk u' p))).trans ?_
      exact ((sndS_J (J₀ := J₀) (Q (Mdl.val hk u p))).trans ((congrArg J₀.J (q2 _)).trans (map_zero _))).symm
  rw [← lA_mapL hk hQ (hc a) u', e1, ← map_neg]
  refine lA_mapL hk (L := (sumCS J₀).J ∘L Q) (M := -(Q ∘L (sumCS J₀).J)) (fun v w => ?_) (fun t => ?_) u
  · change ⟪(sumCS J₀).J (Q v), w⟫ = ⟪v, -(Q ((sumCS J₀).J w))⟫
    rw [hJ, hQ, inner_neg_right]
  · change -((cstJ h0 a).1 t) = -(Q ((sumCS J₀).J (a.1 t)))
    rw [hc (cstJ h0 a) t, cstJ_apply]

/-- **The mean value of the first component is complex linear and does not depend on the second one.** -/
theorem avgL_rel {u u' : Mdl.Sp (SumV V) k hd} (h : CxRel hk u u') :
    avgL (J := sumCS J₀) (Mdl.bas (SumV V)) k hd (sumSmLoop S).2.2 u' = cstJ h0 (avgL (Mdl.bas (SumV V)) k hd (sumSmLoop S).2.2 u) := by
  refine (gI (Mdl.bas (SumV V)) k hd (sumSmLoop S).2.2).injective (LinearMap.ext fun a => ?_)
  rw [gI_avgL, lA_rel h0 h]
  have e : gI (Mdl.bas (SumV V)) k hd (sumSmLoop S).2.2 (cstJ h0 (avgL (Mdl.bas (SumV V)) k hd (sumSmLoop S).2.2 u)) a = -gI (Mdl.bas (SumV V)) k hd (sumSmLoop S).2.2 (avgL (Mdl.bas (SumV V)) k hd (sumSmLoop S).2.2 u) (cstJ h0 a) :=
    lA_rel h0 (hk := hk) (CxRel.cutL h0 test_Psi _) a
  rw [e, gI_avgL]

end Mean

end SFT.Orientation
