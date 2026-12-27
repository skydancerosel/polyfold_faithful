import SFT.Orientation.CapFrames
import SFT.Orientation.ThreeLoops
import SFT.Orientation.StackOrder
import SFT.Orientation.FrameEnds

/-!
# The orientation of the operator of a negative end

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 and Remark 1.9.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.

At a negative end the operator is `C_{S~}`, `S~(t) = -S(-t)`. The operator `C_S` of the positive end and the reflected operator of the negative end glue to an operator which differs from the complex linear operator `C_0` by a compact one. So an orientation `o` of `C_S` determines an orientation of `C_{S~}`, by the condition that the stacked orientation, the upper operator first, is the complex one.

* `revF`: the operator with the loop `S` for `s → -∞` and `0` for `s → +∞`; `revOr`: the orientations of `C_{S~}` and of this operator.
* `spliceCpt_cap`: the four operators.
* **`negOr`**, **`negOr_spec`**, `negOr_unique`: the orientation at the negative end; `negOr_sgn`.
* **`negOr_rot`**: it commutes with the rotation of the marker at a periodic orbit.
* `exists_rot_reverses`: at the bad orbits of an explicit structure the rotation reverses the orientations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped ContDiff Topology Manifold RealInnerProductSpace
open Set Function Filter MeasureTheory Module
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck GWMemoir.NeckNeg SFT.Fredholm

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V} {k : ℕ} {d : ℝ} {hd : 0 ≤ d} {S : SmLoop V}

/-! ## 1. The reflection -/

/-- The reflection as an isomorphism. -/
def reflE (n k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : (Fin n → H k hδ) ≃L[ℝ] (Fin n → H k hδ) := ContinuousLinearEquiv.equivOfInverse (reflN n k hδ) (reflN n k hδ) reflN_reflN reflN_reflN

/-- The reflection with the sign `-1`. -/
def reflE' (n k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : (Fin n → H k hδ) ≃L[ℝ] (Fin n → H k hδ) := (reflE n k hδ).trans (ContinuousLinearEquiv.neg ℝ)

/-- **The reflection takes `D_{Z'}` to `-D_Z`**, `Z(p) = -Z'(-p)`. -/
theorem reflE_dOp {n : ℕ} {δ : ℝ} {hδ : 0 ≤ δ} (hk : 2 ≤ k) {J' : Fin n → Fin n → ℝ} {Z Z' : Fin n → Fin n → ℝ × ℝ → ℝ} (hZ : IsCoefMat Z) (hZ' : IsCoefMat Z') (e : ∀ i l p, Z' i l (-p) = -Z i l p) (u : Fin n → H (k + 1) hδ) :
    dOp k hδ J' Z hZ (reflE n (k + 1) hδ u) = reflE' n k hδ (dOp k hδ J' Z' hZ' u) := funext fun i => by
  change dOp k hδ J' Z hZ (reflN n (k + 1) hδ u) i = -(reflN n k hδ (dOp k hδ J' Z' hZ' u) i)
  rw [reflN_apply, dOp_apply, dOp_apply, tOp_apply, tOp_apply, map_add, map_sum, reflN_apply, GWMemoir.Neck.dsH_reflH_neg, neg_add, ← Finset.sum_neg_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun l _ => ?_)
  rw [map_add, map_smul, reflN_apply, GWMemoir.Neck.dtH_reflH_neg, smul_neg, neg_add, ← reflH_lowH hk, reflH_mulF hk (hZ' i l) (hZ i l) (e i l), neg_neg]

theorem canZ_neg (S : SmLoop V) (i l : Fin (finrank ℝ V)) (p : ℝ × ℝ) : SmLoop.canZ (Mdl.bas V) (Mdl.zeroLoop V) S.neg 0 i l (-p) = -SmLoop.canZ (Mdl.bas V) S (Mdl.zeroLoop V) 0 i l p := by
  have z : ∀ x : ℝ × ℝ, matS (Mdl.bas V) (Mdl.zeroLoop V).1 i l x = 0 := fun _ => inner_zero_right _
  rw [SmLoop.canZ, SmLoop.canZ, z, z, mul_zero, mul_zero, zero_add, add_zero]
  change stdCutoff (0 - -p.1) * ⟪_, -S.1 (-((-p.2 : ℝ) : S¹)) _⟫ = -(stdCutoff (-0 + p.1) * ⟪_, S.1 (p.2 : S¹) _⟫)
  rw [inner_neg_right, AddCircle.coe_neg, neg_neg, zero_sub, neg_neg, neg_zero, zero_add, mul_neg]

/-- The operator with the loop `S` for `s → -∞` and `0` for `s → +∞`. -/
def revOp (J₀ : ComplexStr V) (S : SmLoop V) (k : ℕ) (hd : 0 ≤ d) : Mdl.Sp V (k + 1) hd →L[ℝ] Mdl.Sp V k hd := dOp k hd (matJ (Mdl.bas V) J₀) (SmLoop.canZ (Mdl.bas V) S (Mdl.zeroLoop V) 0) (SmLoop.isCoef_canZ S (Mdl.zeroLoop V) 0)

theorem revOp_refl (hk : 2 ≤ k) (S : SmLoop V) (u : Mdl.Sp V (k + 1) hd) : revOp J₀ S k hd (reflE _ (k + 1) hd u) = reflE' _ k hd (Mdl.capOp J₀ S.neg k hd u) := reflE_dOp hk _ _ (canZ_neg S) u

theorem revOp_eq (hk : 2 ≤ k) (b : CapGap J₀ S.neg d) : revOp J₀ S k b.pos.le = (conjOp (reflE (finrank ℝ V) (k + 1) b.pos.le) (reflE' (finrank ℝ V) k b.pos.le) (capF b k)).1 := ContinuousLinearMap.ext fun v => by
  obtain ⟨w, rfl⟩ := (reflE (finrank ℝ V) (k + 1) b.pos.le).surjective v
  exact (revOp_refl hk S w).trans (conjOp_spec (reflE (finrank ℝ V) (k + 1) b.pos.le) (reflE' (finrank ℝ V) k b.pos.le) (capF b k) w).symm

/-- The same as a Fredholm operator. -/
def revF (hk : 2 ≤ k) (b : CapGap J₀ S.neg d) : FredholmOp (Mdl.Sp V (k + 1) b.pos.le) (Mdl.Sp V k b.pos.le) :=
  ⟨revOp J₀ S k b.pos.le, by rw [revOp_eq hk b]; exact (conjOp (reflE (finrank ℝ V) (k + 1) b.pos.le) (reflE' (finrank ℝ V) k b.pos.le) (capF b k)).2⟩

theorem revF_refl (hk : 2 ≤ k) (b : CapGap J₀ S.neg d) (v : Mdl.Sp V (k + 1) b.pos.le) : (revF hk b).1 (reflE (finrank ℝ V) (k + 1) b.pos.le v) = reflE' (finrank ℝ V) k b.pos.le ((capF b k).1 v) := revOp_refl hk S v

/-- The orientations of `C_{S~}` and of the reflected operator. -/
def revOr (hk : 2 ≤ k) (b : CapGap J₀ S.neg d) (r : Or (capF b k)) : Or (revF hk b) := conjOr (reflE (finrank ℝ V) (k + 1) b.pos.le) (reflE' (finrank ℝ V) k b.pos.le) (revF_refl hk b) r

/-! ## 2. The gluing of the two ends -/

/-- The operator `∂_s + J ∂_t + S(t)` on the cylinder. -/
def midF (J₀ : ComplexStr V) (S : SmLoop V) (k : ℕ) (h0 : 0 < d) (h : ∀ μ ∈ specSet (Fredholm.asymOp J₀ S.1), d < |μ|) : FredholmOp (Mdl.Sp V (k + 1) h0.le) (Mdl.Sp V k h0.le) :=
  ⟨dOp k h0.le (matJ (Mdl.bas V) J₀) (matS (Mdl.bas V) S.1) (isCoef_matS S.2.2), isFredholm_of_surjective_of_finite_ker (isBijective_loop k h0 h S.2.1 S.2.2).2 (by rw [LinearMap.ker_eq_bot.2 (isBijective_loop k h0 h S.2.1 S.2.2).1]; infer_instance)⟩

theorem isIso_midF (h0 : 0 < d) (h : ∀ μ ∈ specSet (Fredholm.asymOp J₀ S.1), d < |μ|) : IsIso (midF J₀ S k h0 h) := isBijective_loop k h0 h S.2.1 S.2.2

theorem neckCoef_cap (S : SmLoop V) : NeckCoef (SmLoop.canZ (Mdl.bas V) (Mdl.zeroLoop V) S 0) (SmLoop.canZ (Mdl.bas V) S (Mdl.zeroLoop V) 0) (matS (Mdl.bas V) S.1) where
  h₁ := SmLoop.isCoef_canZ _ _ _
  h₂ := SmLoop.isCoef_canZ _ _ _
  h₀ := isCoef_matS S.2.2
  right i l _ hx := SmLoop.canZ_right _ _ i l (by linarith)
  left i l _ hx := SmLoop.canZ_left _ _ i l (by linarith)
  const _ _ _ _ _ := rfl

theorem SpliceCpt.congr₃ {X₁ X₂ X₃ X₀ Y₁ Y₂ Y₃ Y₀ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃] [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
    [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [NormedAddCommGroup Y₃] [NormedSpace ℝ Y₃] [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    [CompleteSpace X₁] [CompleteSpace X₂] [CompleteSpace X₃] [CompleteSpace X₀] [CompleteSpace Y₁] [CompleteSpace Y₂] [CompleteSpace Y₃] [CompleteSpace Y₀]
    {R : Fredholm.Splice X₁ X₂ X₃ X₀} {R' : Fredholm.Splice Y₁ Y₂ Y₃ Y₀} {T₁ : FredholmOp X₁ Y₁} {T₂ : FredholmOp X₂ Y₂} {T₃ T₃' : FredholmOp X₃ Y₃} {T₀ : FredholmOp X₀ Y₀} (h : SpliceCpt R R' T₁ T₂ T₃ T₀) (c : Cpt T₃ T₃') : SpliceCpt R R' T₁ T₂ T₃' T₀ where
  k₁₃ := by
    have h1 := ((show IsCompactOperator (T₃'.1 - T₃.1) from c).comp_clm R.c₁₃).add h.k₁₃
    refine cast (congrArg IsCompactOperator (funext fun v => ?_)) h1
    change T₃'.1 (R.c₁₃ v) - T₃.1 (R.c₁₃ v) + (T₃.1 (R.c₁₃ v) - R'.c₁₃ (T₁.1 v)) = T₃'.1 (R.c₁₃ v) - R'.c₁₃ (T₁.1 v)
    abel
  k₂₃ := by
    have h1 := ((show IsCompactOperator (T₃'.1 - T₃.1) from c).comp_clm R.s₂₃).add h.k₂₃
    refine cast (congrArg IsCompactOperator (funext fun v => ?_)) h1
    change T₃'.1 (R.s₂₃ v) - T₃.1 (R.s₂₃ v) + (T₃.1 (R.s₂₃ v) - R'.s₂₃ (T₂.1 v)) = T₃'.1 (R.s₂₃ v) - R'.s₂₃ (T₂.1 v)
    abel
  k₁₀ := h.k₁₀
  k₂₀ := h.k₂₀

/-- **The two ends**: `C_S` and the reflected `C_{S~}` glue to `C_0` and the operator with the loop `S`, up to compact operators. -/
theorem spliceCpt_cap (hk : 2 ≤ k) (a : CapGap J₀ S d) (b : CapGap J₀ S.neg d) (z : CapGap J₀ (Mdl.zeroLoop V) d) (h : ∀ μ ∈ specSet (Fredholm.asymOp J₀ S.1), d < |μ|) :
    SpliceCpt (neckS (finrank ℝ V) (k + 1) a.pos.le 1 2) (neckS (finrank ℝ V) k a.pos.le 1 2) (capF a k) (revF hk b) (capF z k) (midF J₀ S k a.pos h) := by
  let Z := glZ (SmLoop.canZ (Mdl.bas V) (Mdl.zeroLoop V) S 0) (SmLoop.canZ (Mdl.bas V) S (Mdl.zeroLoop V) 0) (matS (Mdl.bas V) S.1) 2
  have hZ : IsCoefMat Z := (neckCoef_cap S).isCoef_glZ 2
  have z0 : ∀ i l (x : ℝ × ℝ), matS (Mdl.bas V) (Mdl.zeroLoop V).1 i l x = 0 := fun _ _ _ => inner_zero_right _
  have hZ0 : ∀ i l (x : ℝ × ℝ), 3 < |x.1| → Z i l x = 0 := fun i l x hx => by
    change SmLoop.canZ (Mdl.bas V) (Mdl.zeroLoop V) S 0 i l (x.1 - -2, x.2) + SmLoop.canZ (Mdl.bas V) S (Mdl.zeroLoop V) 0 i l (x.1 - 2, x.2) + -1 * matS (Mdl.bas V) S.1 i l x = 0
    rcases lt_abs.1 hx with h1 | h1
    · rw [SmLoop.canZ_right _ _ i l (by change 0 + 1 ≤ x.1 - -2; linarith), SmLoop.canZ_right _ _ i l (by change 0 + 1 ≤ x.1 - 2; linarith), z0]
      change matS (Mdl.bas V) S.1 i l x + 0 + _ = 0; ring
    · rw [SmLoop.canZ_left _ _ i l (by change x.1 - -2 ≤ 0 - 1; linarith), SmLoop.canZ_left _ _ i l (by change x.1 - 2 ≤ 0 - 1; linarith), z0]
      change 0 + matS (Mdl.bas V) S.1 i l x + _ = 0; ring
  have hc : IsCompactOperator (dOp k a.pos.le (matJ (Mdl.bas V) J₀) Z hZ - (capF z k).1) := by
    have key := isCompactOperator_mulMat_lowH a.pos.le hZ (k := k) hZ0
    refine cast (congrArg IsCompactOperator (funext fun u => funext fun i => ?_)) key
    have h1 := dOp_sub_dOp (m := k) (hδ := a.pos.le) (J' := matJ (Mdl.bas V) J₀) hZ (fun _ _ => IsCoef.const 0) hZ (fun _ _ _ => (zero_add _).symm) u i
    change mulMat k a.pos.le Z hZ (lowN _ k a.pos.le u) i = dOp k a.pos.le (matJ (Mdl.bas V) J₀) Z hZ u i - Mdl.capOp J₀ (Mdl.zeroLoop V) k a.pos.le u i
    rw [capOp_zero, h1, add_sub_cancel_left, mulMat_apply]; rfl
  have F₃ : (dOp k a.pos.le (matJ (Mdl.bas V) J₀) Z hZ).IsFredholm := by
    have := isFredholm_add_isCompactOperator (capF z k).2 hc
    rwa [add_sub_cancel] at this
  have h1 := spliceCpt_neck (k := k) (hδ := a.pos.le) (J' := matJ (Mdl.bas V) J₀) (neckCoef_cap S) (le_refl (2 : ℝ)) (capF a k).2 (revF hk b).2 F₃ (midF J₀ S k a.pos h).2
  exact h1.congr₃ (T₃' := capF z k) (Cpt.symm (show Cpt (capF z k) ⟨_, F₃⟩ from hc))

/-! ## 3. The orientation at the negative end -/

/-- The complex orientation of `C_0`. -/
def zeroOr (hk : 2 ≤ k) (z : CapGap J₀ (Mdl.zeroLoop V) d) : Or (capF z k) := cxOr (jN_sq (J₀ := J₀) (show 2 ≤ k + 1 by omega)) (jN_sq hk) (capOp_zero_jN hk)

variable (hk : 2 ≤ k) (a : CapGap J₀ S d) (b : CapGap J₀ S.neg d) (z : CapGap J₀ (Mdl.zeroLoop V) d) (h : ∀ μ ∈ specSet (Fredholm.asymOp J₀ S.1), d < |μ|)

/-- **The stacked orientation of the two ends**, the upper operator (with the negative end) first. -/
def capStack (o' : Or (capF b k)) (o : Or (capF a k)) : Or (capF z k) := stackOr (spliceCpt_cap hk a b z h) (isIso_midF a.pos h) (revOr hk b o') o

theorem revOr_sgn (n : ℕ) (r : Or (capF b k)) : revOr hk b (sgn n r) = sgn n (revOr hk b r) := conjOr_sgn _ _ _ n r

theorem capStack_sgn_left (n : ℕ) (o' : Or (capF b k)) (o : Or (capF a k)) : capStack hk a b z h (sgn n o') o = sgn n (capStack hk a b z h o' o) := by
  rw [capStack, capStack, revOr_sgn, stackOr, stackOr, glueOr_sgn_right, sgn_sgn, sgn_sgn]
  exact sgn_congr ⟨par (revF hk b) * par (capF a k) + n, by ring⟩ _

theorem capStack_sgn_right (n : ℕ) (o' : Or (capF b k)) (o : Or (capF a k)) : capStack hk a b z h o' (sgn n o) = sgn n (capStack hk a b z h o' o) := by
  rw [capStack, capStack, stackOr, stackOr, glueOr_sgn_left, sgn_sgn, sgn_sgn]
  exact sgn_congr ⟨par (revF hk b) * par (capF a k) + n, by ring⟩ _

theorem exists_unique_negOr (o : Or (capF a k)) : ∃! o' : Or (capF b k), capStack hk a b z h o' o = zeroOr hk z := by
  obtain ⟨r⟩ : Nonempty (Or (capF b k)) := ⟨rayOfNeZero ℝ _ (stdVec_ne_zero (capF b k))⟩
  have key : ∀ n : ℕ, capStack hk a b z h (sgn n r) o = sgn n (capStack hk a b z h r o) := fun n => capStack_sgn_left hk a b z h n r o
  have k0 := key 0; have k1 := key 1
  have s0 : ∀ {T : FredholmOp (Mdl.Sp V (k + 1) a.pos.le) (Mdl.Sp V k a.pos.le)} (q : Or T), sgn 0 q = q := fun q => sgn_of_even Even.zero q
  rcases eq_or_eq_sgn (capStack hk a b z h r o) (zeroOr hk z) with e | e
  · refine ⟨r, e.symm, fun y hy => ?_⟩
    rcases eq_or_eq_sgn r y with e' | e'
    · exact e'
    · rw [e', k1, e] at hy; exact absurd hy (sgn_one_ne _)
  · refine ⟨sgn 1 r, k1.trans e.symm, fun y hy => ?_⟩
    rcases eq_or_eq_sgn r y with e' | e'
    · rw [e'] at hy; rw [hy] at e; exact absurd e.symm (sgn_one_ne _)
    · exact e'

/-- **The orientation at the negative end.** -/
def negOr (o : Or (capF a k)) : Or (capF b k) := (exists_unique_negOr hk a b z h o).choose

/-- **The characterization**: stacked with `o`, the upper operator first, it gives the complex orientation of `C_0`. -/
theorem negOr_spec (o : Or (capF a k)) : capStack hk a b z h (negOr hk a b z h o) o = zeroOr hk z := (exists_unique_negOr hk a b z h o).choose_spec.1

theorem negOr_unique {o : Or (capF a k)} {o' : Or (capF b k)} (e : capStack hk a b z h o' o = zeroOr hk z) : o' = negOr hk a b z h o := (exists_unique_negOr hk a b z h o).choose_spec.2 o' e

theorem negOr_sgn (n : ℕ) (o : Or (capF a k)) : negOr hk a b z h (sgn n o) = sgn n (negOr hk a b z h o) := by
  refine (negOr_unique hk a b z h ?_).symm
  rw [capStack_sgn_left, capStack_sgn_right, sgn_sgn, negOr_spec, sgn_of_even ⟨n, rfl⟩]

/-! ## 4. The rotation of the marker -/

section Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P : PeriodicOrbit E Q} {ψ : SpecialCoord J (stdCS (n - 1))}

/-- **At a periodic orbit the orientation at the negative end commutes with the rotation of the marker** by `1/κ`; on both ends the rotation is `-1` exactly if the orbit is bad. -/
theorem negOr_rot (hP : IsReebOrbit H P) (hψ : ψ.IsFor P) {d : ℝ} (hd : IsAdmissibleWeight J P d) (hc : d < 2 * Real.pi) (hk : 2 ≤ k) (z : CapGap (stdCS (n - 1)) (Mdl.zeroLoop (GWMemoir.StdE (n - 1))) d) (r : Or (capF (capGap_orbS hP hψ hd hc) k)) :
    negOr hk (capGap_orbS hP hψ hd hc) (capGap_orbS_neg hP hψ hd hc) z (spec_orbS hP hψ hd) (conjOr _ _ (rot_capF_eq P.one_le (orbS_cover hP hψ) _ k) r) =
      conjOr _ _ (rot_capF_eq P.one_le (orbS_neg_cover hP hψ) _ k) (negOr hk (capGap_orbS hP hψ hd hc) (capGap_orbS_neg hP hψ hd hc) z (spec_orbS hP hψ hd) r) := by
  have hn : P.IsNondegenerate H := nondeg_of_admissible hP hψ hd hd.1
  rw [rot_capF_orbit hP hψ hn, rot_capF_orbit_neg hP hψ hn, negOr_sgn]

end Orbit

/-! ## 5. An example -/

/-- **A bad orbit**: for `j` odd and `k` even the orbit `([γ], k, k)` of `hypSH j` on `S¹ × ℝ²` has operators with a gap, and the rotation of the marker by `1/k` reverses every orientation of the operator of the end. -/
theorem exists_rot_reverses {j : ℤ} (hj : Odd j) {k : ℕ} (hk : 1 ≤ k) (hk2 : Even k) (m : ℕ) :
    ∃ (d : ℝ) (h : CapGap (stdCS 1) (orbS ((hypData j).isReebOrbit_orb k hk) ((hypData j).coord_isFor k hk)) d), ∀ r : Or (capF h m),
      conjOr _ _ (rot_capF_eq (LoopData.orb 1 k hk).one_le (orbS_cover ((hypData j).isReebOrbit_orb k hk) ((hypData j).coord_isFor k hk)) h m) r = sgn 1 r := by
  have hn := isNondegenerate_orb j k hk
  have h1 := nd_orbS_of ((hypData j).isReebOrbit_orb k hk) ((hypData j).coord_isFor k hk) hn
  set S := orbS ((hypData j).isReebOrbit_orb k hk) ((hypData j).coord_isFor k hk) with hS
  have g0 : 0 < S.gap (stdCS 1) := S.gap_pos
  refine ⟨min (S.gap (stdCS 1) / 2) 1, CapGap.of_abs (lt_min (half_pos g0) one_pos) ((min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three])) fun μ hμ => ?_, fun r => ?_⟩
  · refine ((min_le_left _ _).trans_lt (half_lt_self g0)).trans_le ?_
    by_contra hc
    exact h1 (S.gap_spec μ hμ (not_le.1 hc).le ▸ hμ)
  · rw [rot_capF_orbit _ _ hn, if_pos (isBad_orb hj hk hk2)]

end SFT.Orientation
