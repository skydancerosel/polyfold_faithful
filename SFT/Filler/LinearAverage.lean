import SFT.Filler.NeckValues
import SFT.Filler.LinearPhase

/-!
# The coretraction with the linear phase condition, at a fixed gluing parameter

Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorem 3.53 and Lemmas 3.54, 3.55.  The averaged standard map is given here by the linear condition of
`SFT.Filler.LinearPhase`, and the cut-off `β(s - R/2 - 2)` is replaced by `F(s - R/2)`, `F = F3 ∘ β`, as in the splicing.

`x = (r, q + h)`, `q` with the coordinates `p = (c^x, c^y, m, ϑ)`, `r > 0`, `a = a(r, p)`.  `d` is a real number with `|d| < η` and `phL m d e = d`, `e` the
middle curve of `h`.

* `linPar`: `p' = (c^x + ε₁, c^y + ε₁, m + d, ϑ)`; **`linVal`**: `h' = π_{(r, p), d} h`, for the projection of the data `shiftNeck`.
* **`valP_linVal`**, **`valN_linVal`**: `h' = (F(s - R/2) (q^x - p'^x + ⊕_a h), F(-s' - R/2) (q^y - p'^y + ⊕_a h))`.
* **`gluedMap_linVal`**: the glued map does not change.
* `avgShift_linVal`, `phL_linVal`: `ε₁(h') = 0` and `phL (m + d) 0 e' = 0`; **`linVal_proj`**: `π_{(r, p')} h' = h'`, for the splicing `π` with the
  asymptotic constants `(1, 0)` and `(0, γ₀'(k · + m + d))`.
* `linVal_rotate`: compatibility with rotations of the decorations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT.Filler

variable {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)
  {γ : C(S1, RN N)} (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (B : PhaseNorm γ) {k : ℤ} (hk : k ≠ 0) {T : ℝ}

/-! ## 1. Definitions -/

/-- The coordinates `(c^x + ε₁, c^y + ε₁, m + d, ϑ)`. -/
def linPar (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (a : ℂ) (p : Par4) (d : ℝ) (h : (orbitSc N δ h0 hmono) 0) : Par4 :=
  (p.1 + avgShift δ h0 hmono a h, p.2.1 + avgShift δ h0 hmono a h, p.2.2.1 + d, p.2.2.2)

variable (δ h0 hmono T) in
/-- The projection of the splicing with the shift `d`, on `H^{3,δ}(D, ℝ × ℝᴺ)`. -/
def linOp (q : PPar) : ScOperator (orbitSc N δ h0 hmono) (orbitSc N δ h0 hmono) :=
  (swapSc N δ h0 hmono).comp (((shiftNeck hγ B T hk).projOp (ℓ := 3) (by norm_num) δ h0 hmono hβ q).comp (unswapSc N δ h0 hmono))

/-- `h' = π_{(r, p), d} h`. -/
def linVal (T : ℝ) (v : ℝ × Par4) (d : ℝ) (h : (orbitSc N δ h0 hmono) 0) : (orbitSc N δ h0 hmono) 0 :=
  linOp δ h0 hmono hβ hγ B hk T (v, d) 0 h

theorem isScFam_linOp (hδ : 0 < δ 0) (n : ℕ) : IsScFam n PPar (orbitSc N δ h0 hmono) (orbitSc N δ h0 hmono)
    (shiftNeck hγ B T hk).D (linOp δ h0 hmono hβ hγ B hk T) :=
  ((shiftNeck hγ B T hk).isScFam_projOp (by norm_num) hβ hδ n).sandwich _ _

lemma linVal_of_zero (p : Par4) (d : ℝ) (h : (orbitSc N δ h0 hmono) 0) : linVal hβ hγ B hk T (0, p) d h = h :=
  congrArg (swapSc N δ h0 hmono 0) ((shiftNeck hγ B T hk).projOp_of_zero (ℓ := 3) (by norm_num) hβ (p := ((0, p), d)) (coreGl_zero T p) 0 _)

/-! ## 2. The coefficients -/

section Coeff

/-- `∑ c_i ⟨tgtForm_i v, y_i⟩ = ⟨v, y⟩`. -/
lemma sum_tgtForm_crd (v : RN N) (y : Tgt N) : ∑ i, tgtForm N i v * crd i y = ⟪y.2, v⟫ := by
  rw [Fintype.sum_option, PiLp.inner_apply]
  refine (congrArg (· + _) (zero_mul _)).trans ((zero_add _).trans ?_)
  exact Finset.sum_congr rfl fun i _ => rfl

variable {r : ℝ} (hr : 0 < r) {p : Par4} (hp : (r, p) ∈ corePar T) {d : ℝ} (hd : |d| < B.η)
  (h : (orbitSc N δ h0 hmono) 0)

/-- The coefficients of `h`. -/
abbrev linLam (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (T : ℝ) (q : PPar) (h : (orbitSc N δ h0 hmono) 0) : Fin 2 → ℝ :=
  (shiftNeck hγ B T hk).lam (ℓ := 3) (by norm_num) δ h0 hmono q 0 (unswapSc N δ h0 hmono 0 h)

variable (ha0 : coreGl T (r, p) ≠ 0)

include hr hp hd ha0 in
/-- The first coefficient is `ε₁`. -/
theorem linLam_zero : linLam hγ B hk δ h0 hmono T ((r, p), d) h 0 = avgShift δ h0 hmono (coreGl T (r, p)) h := by
  have hq : (((r, p), d) : PPar) ∈ (shiftNeck hγ B T hk).D ∩ (shiftNeck hγ B T hk).C := ⟨⟨hp, hd⟩, hr.le⟩
  refine (lam_mid (shiftNeck hγ B T hk) (p := ((r, p), d)) ha0 hp.2 (fun i j t => (shiftNeck hγ B T hk).match_Y _ hq ha0 j i t) h 0).trans ?_
  rw [avgShift_eq ha0 hp.2]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [shiftNeck, shY, if_true, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
  rfl

include hr hp hd ha0 in
/-- The second coefficient is `phL m d e`. -/
theorem linLam_one : linLam hγ B hk δ h0 hmono T ((r, p), d) h 1 =
    phL hγ B k p.2.2.1 d (avgCurve δ h0 hmono (coreGl T (r, p)) h) := by
  have hq : (((r, p), d) : PPar) ∈ (shiftNeck hγ B T hk).D ∩ (shiftNeck hγ B T hk).C := ⟨⟨hp, hd⟩, hr.le⟩
  refine (lam_mid (shiftNeck hγ B T hk) (p := ((r, p), d)) ha0 hp.2 (fun i j t => (shiftNeck hγ B T hk).match_Y _ hq ha0 j i t) h 1).trans ?_
  rw [phL_eq, pairE, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [shiftNeck, shY, one_ne_zero, if_false, mul_assoc]
  rw [← Finset.mul_sum, avgCurve_apply ha0 hp.2, ← sum_tgtForm_crd]
  have e : coveredLoop (velLoop hγ) k ((p.2.2.1 + d : ℝ) : S1) (t : S1) = loopVel γ (k * t + p.2.2.1 + d) := by
    rw [coveredLoop_apply, ← coe_mul_add, velLoop_coe, add_assoc]
  rw [e]; rfl

/-- `∑ λ_j X_j` on `ℝ⁺ × S¹`: the difference of the standard maps. -/
lemma sum_shX (a : ℂ) {c : Fin 2 → ℝ} (h1 : c 0 = avgShift δ h0 hmono a h) (h2 : c 1 = d) (t : ℝ) (z : HalfP) (hz : z.2 = (t : S1))
    (i : Option (Fin N)) : ∑ j, c j * (shX hγ k contDiff_muX).B i j ((((r, p), d) : PPar), t) =
      -crd i (stdP T γ k p z - stdP T γ k (linPar δ h0 hmono a p d h) z) := by
  rw [Fin.sum_univ_two, h1, h2]
  have e : γ (k • z.2 + ((p.2.2.1 + d : ℝ) : S1)) - γ (k • z.2 + (p.2.2.1 : S1)) = d • velAverage γ (k * t + p.2.2.1) d := by
    rw [hz]; exact loop_shift_sub hγ k t _ d
  have e2 : tgtForm N i (γ (k • z.2 + ((p.2.2.1 + d : ℝ) : S1)) - γ (k • z.2 + (p.2.2.1 : S1))) =
      d * tgtForm N i (velAverage γ (k * t + p.2.2.1) d) := by rw [e, map_smul, smul_eq_mul]
  rw [crd_sub]
  simp only [shX, if_true, one_ne_zero, if_false, muX]
  rw [← e2]
  cases i with
  | none =>
    simp only [if_true, tgtForm, zero_apply, add_zero, mul_one]
    change _ = -((T * z.1 + p.1) - (T * z.1 + (p.1 + avgShift δ h0 hmono a h)))
    ring
  | some i =>
    simp only [reduceCtorEq, if_false, mul_zero, zero_add]
    rw [map_sub]
    change _ = -(γ (k • z.2 + (p.2.2.1 : S1)) i - γ (k • z.2 + ((p.2.2.1 + d : ℝ) : S1)) i)
    rw [neg_sub]; rfl

/-- `∑ λ_j X_j` on `ℝ⁻ × S¹`. -/
lemma sum_shX' (a : ℂ) {c : Fin 2 → ℝ} (h1 : c 0 = avgShift δ h0 hmono a h) (h2 : c 1 = d) (t : ℝ) (z : HalfN) (hz : z.2 = (t : S1))
    (i : Option (Fin N)) : ∑ j, c j * (shX hγ k (contDiff_muY k)).B i j ((((r, p), d) : PPar), t) =
      -crd i (stdN T γ k p z - stdN T γ k (linPar δ h0 hmono a p d h) z) := by
  rw [Fin.sum_univ_two, h1, h2]
  have hm : ∀ m : ℝ, k • z.2 + ((m : ℝ) : S1) + k • (p.2.2.2 : S1) = k • z.2 + ((m + k * p.2.2.2 : ℝ) : S1) := fun m => by
    rw [add_assoc, AddCircle.coe_add, ← AddCircle.coe_zsmul, zsmul_eq_mul]
  have e : γ (k • z.2 + ((p.2.2.1 + k * p.2.2.2 + d : ℝ) : S1)) - γ (k • z.2 + ((p.2.2.1 + k * p.2.2.2 : ℝ) : S1)) =
      d • velAverage γ (k * t + (p.2.2.1 + k * p.2.2.2)) d := by
    rw [hz]; exact loop_shift_sub hγ k t _ d
  have e2 : tgtForm N i (γ (k • z.2 + ((p.2.2.1 + k * p.2.2.2 + d : ℝ) : S1)) - γ (k • z.2 + ((p.2.2.1 + k * p.2.2.2 : ℝ) : S1))) =
      d * tgtForm N i (velAverage γ (k * t + (p.2.2.1 + k * p.2.2.2)) d) := by rw [e, map_smul, smul_eq_mul]
  rw [crd_sub]
  simp only [shX, if_true, one_ne_zero, if_false, muY]
  rw [← e2]
  cases i with
  | none =>
    simp only [if_true, tgtForm, zero_apply, add_zero, mul_one]
    change _ = -((T * z.1 + p.2.1) - (T * z.1 + (p.2.1 + avgShift δ h0 hmono a h)))
    ring
  | some i =>
    simp only [reduceCtorEq, if_false, mul_zero, zero_add]
    rw [map_sub]
    change _ = -(γ (k • z.2 + (p.2.2.1 : S1) + k • (p.2.2.2 : S1)) i - γ (k • z.2 + ((p.2.2.1 + d : ℝ) : S1) + k • (p.2.2.2 : S1)) i)
    rw [neg_sub, hm, hm, add_right_comm p.2.2.1 d]; rfl

end Coeff

/-! ## 3. The values -/

section Values

variable (T k) in
/-- **The data at one point**: `r > 0`, `(r, p)` in the domain, `a` the gluing parameter, and `d` the solution of the linear phase condition. -/
structure LinSol (r : ℝ) (p : Par4) (a : ℂ) (d : ℝ) (h : (orbitSc N δ h0 hmono) 0) : Prop where
  pos : 0 < r
  mem : (r, p) ∈ corePar T
  gl : coreGl T (r, p) = a
  lt : |d| < B.η
  eq : phL hγ B k p.2.2.1 d (avgCurve δ h0 hmono a h) = d

variable {hγ B} {r : ℝ} {p : Par4} {a : ℂ} {d : ℝ} {h : (orbitSc N δ h0 hmono) 0} (hT : 0 < T) (L : LinSol hγ B k T r p a d h)

include hT L in
lemma LinSol.ne : a ≠ 0 := L.gl ▸ (coreGl_adapted hT L.pos L.mem).1

include L in
lemma LinSol.small : ‖a‖ < 1 / 4 := L.gl ▸ L.mem.2

include hT L in
lemma LinSol.adapted : Adapted T (expProfile r) a p := L.gl ▸ (coreGl_adapted hT L.pos L.mem).2

include hT L in
/-- **The values of `h'` on `ℝ⁺ × S¹`.** -/
theorem valP_linVal (z : HalfP) : valP (linVal hβ hγ B hk T (r, p) d h) z =
    if hz : z.1.1 ≤ glLength a then F3 (β (z.1.1 - glLength a / 2)) •
      (stdP T γ k p z - stdP T γ k (linPar δ h0 hmono a p d h) z + glueVal β a h z hz) else 0 := by
  have ha0 := L.ne hT
  obtain ⟨hr, hp, e, hd, he⟩ := L
  subst e
  refine crd_ext fun i => ?_
  obtain ⟨t, ht⟩ := coeCircle_surj z.2
  have h1 := valP_projOp (shiftNeck hγ B T hk) (h0 := h0) (hmono := hmono) hβ (p := ((r, p), d)) ha0 hp.2 h z ht.symm i
  refine h1.trans ?_
  have h2 := sum_shX (k := k) (T := T) (r := r) (p := p) (d := d) hγ h (coreGl T (r, p)) (linLam_zero hγ B hk hr hp hd h ha0)
    ((linLam_one hγ B hk hr hp hd h ha0).trans he) t z ht.symm i
  split_ifs with hz h3 h3
  · rw [crd_smul, crd_add]
    refine congrArg _ ?_
    refine (congrArg (_ - ·) h2).trans ?_
    rw [sub_neg_eq_add, add_comm]; rfl
  · exact absurd hz h3
  · exact absurd h3 hz
  · exact (crd_zero i).symm

include hT L in
/-- **The values of `h'` on `ℝ⁻ × S¹`.** -/
theorem valN_linVal (z : HalfN) : valN (linVal hβ hγ B hk T (r, p) d h) z =
    if hz : -glLength a ≤ z.1.1 then F3 (β (-z.1.1 - glLength a / 2)) •
      (stdN T γ k p z - stdN T γ k (linPar δ h0 hmono a p d h) z + glueVal β a h
        (upPt (glLength a) (glTwist a : S1) z hz) (upPt_le hz)) else 0 := by
  have ha0 := L.ne hT
  obtain ⟨hr, hp, e, hd, he⟩ := L
  subst e
  refine crd_ext fun i => ?_
  obtain ⟨t, ht⟩ := coeCircle_surj z.2
  have h1 := valN_projOp (shiftNeck hγ B T hk) (h0 := h0) (hmono := hmono) hβ (p := ((r, p), d)) ha0 hp.2 h z ht.symm i
  refine h1.trans ?_
  have h2 := sum_shX' (k := k) (T := T) (r := r) (p := p) (d := d) hγ h (coreGl T (r, p)) (linLam_zero hγ B hk hr hp hd h ha0)
    ((linLam_one hγ B hk hr hp hd h ha0).trans he) t z ht.symm i
  split_ifs with hz h3 h3
  · rw [crd_smul, crd_add]
    refine congrArg _ ?_
    refine (congrArg (_ - ·) h2).trans ?_
    rw [sub_neg_eq_add, add_comm]; rfl
  · exact absurd hz h3
  · exact absurd h3 hz
  · exact (crd_zero i).symm

lemma adapted_linPar {φ : ℝ} (had : Adapted T φ a p) (d : ℝ) (h : (orbitSc N δ h0 hmono) 0) :
    Adapted T φ a (linPar δ h0 hmono a p d h) := ⟨had.1.trans (by simp only [linPar]; ring), had.2⟩

/-- The gluing parameter does not change. -/
lemma coreGl_linPar (r : ℝ) (p : Par4) (a : ℂ) (d : ℝ) (h : (orbitSc N δ h0 hmono) 0) :
    coreGl T (r, linPar δ h0 hmono a p d h) = coreGl T (r, p) := by
  have e : p.2.1 + avgShift δ h0 hmono a h - (p.1 + avgShift δ h0 hmono a h) = p.2.1 - p.1 := by ring
  change orbitGluing T r (p.2.1 + avgShift δ h0 hmono a h - (p.1 + avgShift δ h0 hmono a h)) p.2.2.2 = _
  rw [e]; rfl

lemma linPar_mem {r : ℝ} {p : Par4} (hp : (r, p) ∈ corePar T) (a : ℂ) (d : ℝ) (h : (orbitSc N δ h0 hmono) 0) :
    (r, linPar δ h0 hmono a p d h) ∈ corePar T := by
  refine ⟨?_, (congrArg norm (coreGl_linPar r p a d h)).trans_lt hp.2⟩
  have e : (linPar δ h0 hmono a p d h).2.1 - (linPar δ h0 hmono a p d h).1 = p.2.1 - p.1 := add_sub_add_right_eq_sub _ _ _
  change (r, (linPar δ h0 hmono a p d h).2.1 - (linPar δ h0 hmono a p d h).1) ∈ rhoDomain T
  rw [e]; exact hp.1

include hT L in
/-- **Gluing the new element**: `⊕_a h' = q^x - p'^x + ⊕_a h` on `Z_a`. -/
theorem glueVal_linVal (z : HalfP) (hz : z.1.1 ≤ glLength a) :
    glueVal β a (linVal hβ hγ B hk T (r, p) d h) z hz =
      stdP T γ k p z - stdP T γ k (linPar δ h0 hmono a p d h) z + glueVal β a h z hz := by
  have had := L.adapted hT
  have h1 : -glLength a ≤ (lowPt (glLength a) (glTwist a : S1) z hz).1.1 := by
    have h2 : (0 : ℝ) ≤ z.1.1 := z.1.2
    change -glLength a ≤ z.1.1 - glLength a
    linarith
  have h3 : stdN T γ k p (lowPt (glLength a) (glTwist a : S1) z hz) -
      stdN T γ k (linPar δ h0 hmono a p d h) (lowPt (glLength a) (glTwist a : S1) z hz) =
        stdP T γ k p z - stdP T γ k (linPar δ h0 hmono a p d h) z := by
    rw [← stdN_lowPt k had z hz, ← stdN_lowPt k (adapted_linPar had d h) z hz, add_sub_add_left_eq_sub]
  have h4 : glueVal β a h (upPt (glLength a) (glTwist a : S1) (lowPt (glLength a) (glTwist a : S1) z hz) h1) (upPt_le h1) =
      glueVal β a h z hz := by
    have e := upPt_lowPt hz h1
    simp only [e]
  rw [glueVal, valP_linVal hβ hk hT L, valN_linVal hβ hk hT L, dif_pos hz, dif_pos h1, h3, h4]
  set V := stdP T γ k p z - stdP T γ k (linPar δ h0 hmono a p d h) z + glueVal β a h z hz
  have e1 : -(lowPt (glLength a) (glTwist a : S1) z hz).1.1 - glLength a / 2 = -(z.1.1 - glLength a / 2) := by
    change -(z.1.1 - glLength a) - glLength a / 2 = _
    ring
  rw [e1, smul_smul, smul_smul, ← add_smul, beta_F3_add hβ, one_smul]

include hT L in
/-- **The glued map does not change** (Notes II, Lemma 3.54, for the linear condition). -/
theorem gluedMap_linVal (z : HalfP) (hz : z.1.1 ≤ glLength a) :
    gluedMap β T (expProfile r) γ k a (linPar δ h0 hmono a p d h) (linVal hβ hγ B hk T (r, p) d h) z hz =
      gluedMap β T (expProfile r) γ k a p h z hz := by
  rw [gluedMap_eq hβ k (adapted_linPar (L.adapted hT) d h), gluedMap_eq hβ k (L.adapted hT), glueVal_linVal hβ hk hT L]
  abel

/-! ### The middle values -/

include hT L in
theorem midVal_linVal (ha0 : a ≠ 0) (t : S1) : midVal ha0 L.small (linVal hβ hγ B hk T (r, p) d h) t =
    (-avgShift δ h0 hmono a h, coveredLoop γ k (p.2.2.1 : S1) t - coveredLoop γ k ((p.2.2.1 + d : ℝ) : S1) t) +
      midVal ha0 L.small h t := by
  rw [midVal_eq_glueVal hβ, midVal_eq_glueVal hβ, glueVal_linVal hβ hk hT L]
  congr 1
  refine Prod.ext ?_ rfl
  change (T * _ + p.1) - (T * _ + (p.1 + avgShift δ h0 hmono a h)) = _
  ring

include hT L in
/-- The new `ε₁` is `0`. -/
theorem avgShift_linVal : avgShift δ h0 hmono a (linVal hβ hγ B hk T (r, p) d h) = 0 := by
  have ha0 := L.ne hT
  rw [avgShift_eq ha0 L.small]
  have h1 : ∀ t : ℝ, (midVal ha0 L.small (linVal hβ hγ B hk T (r, p) d h) (t : S1)).1 =
      -avgShift δ h0 hmono a h + (midVal ha0 L.small h (t : S1)).1 := fun t => by
    rw [midVal_linVal hβ hk hT L]; rfl
  simp only [h1]
  have h2 : Continuous fun t : ℝ => (midVal ha0 L.small h (t : S1)).1 :=
    continuous_fst.comp ((continuous_midVal ha0 L.small h).comp continuous_coeCircle)
  rw [intervalIntegral.integral_add intervalIntegrable_const (h2.intervalIntegrable _ _), ← avgShift_eq ha0 L.small]
  simp

include hT L in
/-- The new middle curve is `γ₀(k · + m) - γ₀(k · + m + d) + e`. -/
theorem avgCurve_linVal : avgCurve δ h0 hmono a (linVal hβ hγ B hk T (r, p) d h) =
    coveredLoop γ k (p.2.2.1 : S1) - coveredLoop γ k ((p.2.2.1 + d : ℝ) : S1) + avgCurve δ h0 hmono a h := by
  ext1 t
  rw [avgCurve_apply (L.ne hT) L.small, midVal_linVal hβ hk hT L, ContinuousMap.add_apply, avgCurve_apply (L.ne hT) L.small]
  rfl

include hT L in
/-- **The new element satisfies the condition with `d = 0`.** -/
theorem LinSol.next : LinSol hγ B k T r (linPar δ h0 hmono a p d h) a 0 (linVal hβ hγ B hk T (r, p) d h) where
  pos := L.pos
  mem := linPar_mem L.mem a d h
  gl := (coreGl_linPar r p a d h).trans L.gl
  lt := by rw [abs_zero]; exact B.η_pos
  eq := by
    rw [avgCurve_linVal hβ hk hT L, phL_eq, add_zero]
    exact mul_eq_zero_of_right _ ((phL_eq_iff hγ B hk L.lt _).1 L.eq)

lemma linPar_zero (hs : avgShift δ h0 hmono a h = 0) : linPar δ h0 hmono a p 0 h = p := by
  simp [linPar, hs]

include hT L in
/-- **The new element lies in the splicing core**: `π_{(r, p')} h' = h'`, where `π` is the splicing (`d = 0`) with the asymptotic constants
`(1, 0)` and `(0, γ₀'(k · + m(p')))`. -/
theorem linVal_proj : linVal hβ hγ B hk T (r, linPar δ h0 hmono a p d h) 0 (linVal hβ hγ B hk T (r, p) d h) =
    linVal hβ hγ B hk T (r, p) d h := by
  have L' := L.next hβ hk hT
  have e := linPar_zero (p := linPar δ h0 hmono a p d h) (avgShift_linVal hβ hk hT L)
  refine val_ext (funext fun z => ?_) (funext fun z => ?_)
  · rw [valP_linVal hβ hk hT L', e, valP_linVal hβ hk hT L]
    split_ifs with hz
    · rw [sub_self, zero_add, glueVal_linVal hβ hk hT L]
    · rfl
  · rw [valN_linVal hβ hk hT L', e, valN_linVal hβ hk hT L]
    split_ifs with hz
    · have had := L.adapted hT
      have e3 : ∀ q : Par4, Adapted T (expProfile r) a q → stdN T γ k q z =
          -(expProfile r, (0 : RN N)) + stdP T γ k q (upPt (glLength a) (glTwist a : S1) z hz) := fun q hq => by
        rw [← stdN_lowPt k hq _ (upPt_le hz), lowPt_upPt, neg_add_cancel_left]
      rw [sub_self, zero_add, glueVal_linVal hβ hk hT L, e3 p had, e3 _ (adapted_linPar had d h), add_sub_add_left_eq_sub]
    · rfl

/-- **The converse**: if `π_{(r, p)} h = h`, then `ε₁ = 0` and `d = 0` solves the phase condition. -/
theorem linSol_of_proj (hT : 0 < T) (hr : 0 < r) (hp : (r, p) ∈ corePar T) (e : coreGl T (r, p) = a)
    (h1 : linVal hβ hγ B hk T (r, p) 0 h = h) : avgShift δ h0 hmono a h = 0 ∧ LinSol hγ B k T r p a 0 h := by
  subst e
  have ha0 := (coreGl_adapted hT hr hp).1
  have h0' : |(0 : ℝ)| < B.η := by rw [abs_zero]; exact B.η_pos
  have hq : (((r, p), 0) : PPar) ∈ (shiftNeck hγ B T hk).D ∩ (shiftNeck hγ B T hk).C := ⟨⟨hp, h0'⟩, hr.le⟩
  have h2 : linLam hγ B hk δ h0 hmono T ((r, p), 0) h = 0 := by
    have h3 := (shiftNeck hγ B T hk).lam_projOp (ℓ := 3) (h0 := h0) (hmono := hmono) (by norm_num) hβ hq ha0 0 (unswapSc N δ h0 hmono 0 h)
    have h4 : (shiftNeck hγ B T hk).projOp (ℓ := 3) (by norm_num) δ h0 hmono hβ ((r, p), 0) 0 (unswapSc N δ h0 hmono 0 h) =
        unswapSc N δ h0 hmono 0 h := congrArg (unswapSc N δ h0 hmono 0) h1
    rw [h4] at h3; exact h3
  have h5 := linLam_zero hγ B hk hr hp h0' h ha0
  have h6 := linLam_one hγ B hk hr hp h0' h ha0
  rw [h2] at h5 h6
  exact ⟨h5.symm, hr, hp, rfl, h0', h6.symm⟩

/-! ### Dependence on the glued map -/

include hβ in
/-- The middle curves from the glued maps. -/
lemma curve_of_glued (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 4) {p p' : Par4} {h h' : (orbitSc N δ h0 hmono) 0}
    (hg : ∀ (z : HalfP) (hz : z.1.1 ≤ glLength a), stdP T γ k p z + glueVal β a h z hz = stdP T γ k p' z + glueVal β a h' z hz) :
    p.1 + avgShift δ h0 hmono a h = p'.1 + avgShift δ h0 hmono a h' ∧
      coveredLoop γ k (p.2.2.1 : S1) + avgCurve δ h0 hmono a h = coveredLoop γ k (p'.2.2.1 : S1) + avgCurve δ h0 hmono a h' := by
  have h1 : ∀ t : S1, stdP T γ k p (midP (glLength_nonneg' ha0 ha) t) + midVal ha0 ha h t =
      stdP T γ k p' (midP (glLength_nonneg' ha0 ha) t) + midVal ha0 ha h' t := fun t => by
    rw [midVal_eq_glueVal hβ, midVal_eq_glueVal hβ]; exact hg _ _
  constructor
  · have h2 : ∀ h : (orbitSc N δ h0 hmono) 0, IntervalIntegrable (fun t : ℝ => (midVal ha0 ha h (t : S1)).1) volume 0 1 := fun h =>
      (continuous_fst.comp ((continuous_midVal ha0 ha h).comp continuous_coeCircle)).intervalIntegrable _ _
    have h3 : ∀ t : ℝ, p.1 + (midVal ha0 ha h (t : S1)).1 = p'.1 + (midVal ha0 ha h' (t : S1)).1 := fun t => by
      have h4 : T * _ + p.1 + (midVal ha0 ha h (t : S1)).1 = T * _ + p'.1 + (midVal ha0 ha h' (t : S1)).1 := congrArg Prod.fst (h1 t)
      rw [add_assoc, add_assoc] at h4
      exact add_left_cancel h4
    have h5 := intervalIntegral.integral_congr (a := (0 : ℝ)) (b := 1) (μ := volume) fun t _ => h3 t
    rw [intervalIntegral.integral_add intervalIntegrable_const (h2 h), intervalIntegral.integral_add intervalIntegrable_const (h2 h'),
      ← avgShift_eq ha0 ha, ← avgShift_eq ha0 ha] at h5
    simpa using h5
  · ext1 t
    rw [ContinuousMap.add_apply, ContinuousMap.add_apply, avgCurve_apply ha0 ha, avgCurve_apply ha0 ha]
    exact congrArg Prod.snd (h1 t)

include hT L in
/-- **Two elements with the same `r`, `a` and glued map have the same image**, if the phases `m + d` agree in `S¹`. -/
theorem linVal_congr {p' : Par4} {d' : ℝ} {h' : (orbitSc N δ h0 hmono) 0} (L' : LinSol hγ B k T r p' a d' h')
    (hg : ∀ (z : HalfP) (hz : z.1.1 ≤ glLength a), stdP T γ k p z + glueVal β a h z hz = stdP T γ k p' z + glueVal β a h' z hz)
    (hd : ((p'.2.2.1 + d' : ℝ) : S1) = ((p.2.2.1 + d : ℝ) : S1)) :
    RotPar k 0 0 (linPar δ h0 hmono a p d h) (linPar δ h0 hmono a p' d' h') ∧
      linVal hβ hγ B hk T (r, p') d' h' = linVal hβ hγ B hk T (r, p) d h := by
  have had := L.adapted hT
  have had' := L'.adapted hT
  have c1 := (curve_of_glued hβ (L.ne hT) L.small hg).1
  have c2 : p.2.1 + avgShift δ h0 hmono a h = p'.2.1 + avgShift δ h0 hmono a h' := by linarith [had.1, had'.1]
  have c4 : (p'.2.2.2 : S1) = (p.2.2.2 : S1) := had'.2.symm.trans had.2
  refine ⟨⟨c1.symm, c2.symm, hd.trans (by rw [smul_zero, add_zero]; rfl), c4.trans (by rw [sub_zero, sub_zero]; rfl)⟩, ?_⟩
  have eP : ∀ z, stdP T γ k (linPar δ h0 hmono a p' d' h') z = stdP T γ k (linPar δ h0 hmono a p d h) z := fun z => by
    simp only [stdP, linPar, c1, hd]
  have eN : ∀ z, stdN T γ k (linPar δ h0 hmono a p' d' h') z = stdN T γ k (linPar δ h0 hmono a p d h) z := fun z => by
    simp only [stdN, linPar, c2, c4, hd]
  have g2 : ∀ (z : HalfN) (hz : -glLength a ≤ z.1.1), stdN T γ k p' z + glueVal β a h' (upPt (glLength a) (glTwist a : S1) z hz)
      (upPt_le hz) = stdN T γ k p z + glueVal β a h (upPt (glLength a) (glTwist a : S1) z hz) (upPt_le hz) := fun z hz => by
    have hl : lowPt (glLength a) (glTwist a : S1) (upPt (glLength a) (glTwist a : S1) z hz) (upPt_le hz) = z :=
      Prod.ext (Subtype.ext (add_sub_cancel_right _ _)) (add_sub_cancel_right _ _)
    have := hg (upPt (glLength a) (glTwist a : S1) z hz) (upPt_le hz)
    rw [← stdN_lowPt k had _ (upPt_le hz), ← stdN_lowPt k had' _ (upPt_le hz), hl, add_assoc, add_assoc] at this
    exact (add_left_cancel this).symm
  refine val_ext (funext fun z => ?_) (funext fun z => ?_)
  · rw [valP_linVal hβ hk hT L', valP_linVal hβ hk hT L]
    split_ifs with hz
    · rw [eP, sub_add_eq_add_sub, sub_add_eq_add_sub, hg z hz]
    · rfl
  · rw [valN_linVal hβ hk hT L', valN_linVal hβ hk hT L]
    split_ifs with hz
    · rw [eN, sub_add_eq_add_sub, sub_add_eq_add_sub, g2 z hz]
    · rfl

/-! ### Rotations -/

include hβ hT L in
/-- The rotated element. -/
theorem LinSol.rotate {θ θ' : S1} {p' : Par4} (hp : RotPar k θ θ' p p') :
    LinSol hγ B k T r p' (coreGl T (r, p')) d (rotSc N δ h0 hmono θ (-θ') 0 h) ∧ glLength (coreGl T (r, p')) = glLength a ∧
      (glTwist (coreGl T (r, p')) : S1) = (glTwist a : S1) - θ - θ' := by
  have ha0 := L.ne hT
  have had := L.adapted hT
  have ha := L.small
  have h1 : (r, p'.2.1 - p'.1) ∈ rhoDomain T := by rw [hp.1, hp.2.1]; exact L.mem.1
  have hn : ‖coreGl T (r, p')‖ = ‖a‖ := by
    rw [← L.gl]
    refine (norm_orbitGluing L.pos.le h1 _).trans ((norm_orbitGluing L.pos.le L.mem.1 _).trans ?_).symm
    change orbitRho T r (p.2.1 - p.1) = orbitRho T r (p'.2.1 - p'.1)
    rw [hp.1, hp.2.1]
  have hx' : (r, p') ∈ corePar T := ⟨h1, hn.trans_lt ha⟩
  obtain ⟨ha0', had'⟩ := coreGl_adapted hT L.pos hx'
  have hl : glLength (coreGl T (r, p')) = glLength a := congrArg expProfile hn
  have hϑ : (glTwist (coreGl T (r, p')) : S1) = (glTwist a : S1) - θ - θ' := by rw [had.2, had'.2, hp.2.2.2]
  exact ⟨⟨L.pos, hx', rfl, L.lt, (phL_rot hγ B k hp.2.2.1 (avgCurve_rot hβ ha0 ha h ha0' hx'.2 hl hϑ) d).trans L.eq⟩, hl, hϑ⟩

include hT L in
/-- **The map commutes with the rotations** of the decorations and with the choice of the real representatives of the angles. -/
theorem linVal_rotate {θ θ' : S1} {p' : Par4} (hp : RotPar k θ θ' p p') :
    RotPar k θ θ' (linPar δ h0 hmono a p d h) (linPar δ h0 hmono (coreGl T (r, p')) p' d (rotSc N δ h0 hmono θ (-θ') 0 h)) ∧
      linVal hβ hγ B hk T (r, p') d (rotSc N δ h0 hmono θ (-θ') 0 h) = rotSc N δ h0 hmono θ (-θ') 0 (linVal hβ hγ B hk T (r, p) d h) := by
  obtain ⟨L', hl, hϑ⟩ := L.rotate hβ hT hp
  set a' := coreGl T (r, p')
  have e1 := avgShift_rot hβ (L.ne hT) L.small h (L'.ne hT) L'.small hl hϑ
  have hq : RotPar k θ θ' (linPar δ h0 hmono a p d h) (linPar δ h0 hmono a' p' d (rotSc N δ h0 hmono θ (-θ') 0 h)) := by
    refine ⟨congrArg₂ (· + ·) hp.1 e1, congrArg₂ (· + ·) hp.2.1 e1, ?_, hp.2.2.2⟩
    change ((p'.2.2.1 + d : ℝ) : S1) = ((p.2.2.1 + d : ℝ) : S1) + _
    rw [AddCircle.coe_add, hp.2.2.1, AddCircle.coe_add]
    abel
  refine ⟨hq, val_ext (funext fun z => ?_) (funext fun z => ?_)⟩
  · rw [valP_rotSc, valP_linVal hβ hk hT L', valP_linVal hβ hk hT L]
    by_cases hz : z.1.1 ≤ glLength a
    · have e0 : z.1.1 - glLength a' / 2 = z.1.1 - glLength a / 2 := by rw [hl]
      rw [dif_pos (hl.symm ▸ hz : z.1.1 ≤ glLength a'), dif_pos hz, stdP_rot k T hp, stdP_rot k T hq, glueVal_rot h hl hϑ, e0]
    · rw [dif_neg (fun h' => hz (hl ▸ h') : ¬ z.1.1 ≤ glLength a'), dif_neg hz]
  · rw [valN_rotSc, valN_linVal hβ hk hT L', valN_linVal hβ hk hT L]
    by_cases hz : -glLength a ≤ z.1.1
    · have hz' : -glLength a' ≤ z.1.1 := hl.symm ▸ hz
      have e0 : -z.1.1 - glLength a' / 2 = -z.1.1 - glLength a / 2 := by rw [hl]
      have e : ((upPt (glLength a') (glTwist a' : S1) z hz').1, (upPt (glLength a') (glTwist a' : S1) z hz').2 + θ) =
          upPt (glLength a) (glTwist a : S1) (z.1, z.2 + -θ') hz := by
        refine Prod.ext (Subtype.ext ?_) ?_
        · change z.1.1 + glLength a' = z.1.1 + glLength a
          rw [hl]
        · change z.2 + (glTwist a' : S1) + θ = z.2 + -θ' + (glTwist a : S1)
          rw [hϑ]; abel
      rw [dif_pos hz', dif_pos hz, stdN_rot k T hp, stdN_rot k T hq, glueVal_rot h hl hϑ, e0]
      simp only [e]
    · rw [dif_neg (fun h' => hz (hl ▸ h') : ¬ -glLength a' ≤ z.1.1), dif_neg hz]

end Values

end SFT.Filler
