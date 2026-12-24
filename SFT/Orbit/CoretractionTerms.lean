import SFT.Orbit.AverageProducts
import SFT.Orbit.GluedMaps
import SFT.Orbit.OrbitCover

/-!
# The terms of the second coretraction, and their values

Fish–Hofer, *Polyfold and SFT Notes II: Local-Local M-Polyfold Constructions* (arXiv 1808.04939), Sections 3.3 to 3.5, in
the coordinates `(c^x, c^y, m, ϑ) ∈ ℝ⁴`, `h ∈ H^{3,δ}(D, ℝ × ℝᴺ)`.  The gluing parameter `a ∈ ℂ` is a variable of its
own here; `R = φ(|a|)`, and `ϑ(a)` is its twist.

* `stdP`, `stdN`: `q^x(s,t) = (Ts + c^x, γ₀(kt + m))`, `q^y(s',t') = (Ts' + c^y, γ₀(kt' + m + kϑ))`.
* `midVal a h`: the loop `½ [h^x(R/2, t) + h^y(-R/2, t - ϑ(a))]` in `ℝ × ℝᴺ`; `avgCurve a h` is its `ℝᴺ`-component `e`
  as an element of `C⁰(S¹, ℝᴺ)` (`avgCurve_apply`), `avgShift a h = ε₁` is the average of its first component
  (`avgShift_eq`), `avgPhase = Δ` is the phase shift.
* **`avgPar`**: `(c^x + ε₁, c^y + ε₁, m + Δ, ϑ)`, the coordinates of the averaged standard map `p`.
* **`diffTerm`**: the pair `𝒟 = (β(s - R/2 - 2)(q^x - p^x), β(-s' - R/2 - 2)(q^y - p^y))` (Notes II, (3.27)) as an element of
  `H^{3,δ}(D, ℝ × ℝᴺ)`; its values: **`valP_diffTerm`**, **`valN_diffTerm`**.
* `valP_gluSc`, `valN_gluSc`: the values of `β_{-2} · ⊕_a(h)`.
* **`isScSmooth_avgPar`**, **`isScSmooth_diffTerm`**: for sc-smooth `a`, `(c^x, c^y, m, ϑ)`, `h`, with `|a| < 1/4`, both are
  sc-smooth, `a = 0` included; there `avgPar_zero`: `p = q`, and `diffTerm_zero`: `𝒟 = 0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory
open scoped Manifold ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck

noncomputable section

namespace SFT

open PointedDisk DiskPair
open SFT.Orbit (SobModel)

variable {N : ℕ}

/-! ## 1. Coordinates on `ℝ × ℝᴺ` -/

section Coord

variable (N) in
/-- `(z_i)_i ↦ (z_1, …, z_N)`, the `ℝᴺ`-component of a point of `ℝ × ℝᴺ` given by its coordinates. -/
def tgtMap : (Option (Fin N) → ℝ) →L[ℝ] RN N := LinearMap.toContinuousLinearMap
  { toFun := fun z => (ofCrd (N := N) z).2
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

lemma tgtMap_apply (z : Option (Fin N) → ℝ) : tgtMap N z = (ofCrd (N := N) z).2 := rfl

variable (N) in
/-- The linear form on `ℝᴺ` for a coordinate of `ℝ × ℝᴺ`: `0` for the first one, and the coordinates of `ℝᴺ`. -/
def tgtForm : Option (Fin N) → RN N →L[ℝ] ℝ
  | none => 0
  | some i => EuclideanSpace.proj i

lemma tgtForm_apply (i : Option (Fin N)) (v : RN N) : tgtForm N i v = crd (N := N) i ((0 : ℝ), v) := by
  cases i <;> rfl

end Coord

/-! ## 2. The standard maps -/

section Std

/-- `q^x(s,t) = (Ts + c^x, γ₀(kt + m))` for `p = (c^x, c^y, m, ϑ)`. -/
def stdP (T : ℝ) (γ : S1 → RN N) (k : ℤ) (p : Par4) (z : HalfP) : Tgt N :=
  (T * z.1 + p.1, γ (k • z.2 + (p.2.2.1 : S1)))

/-- `q^y(s',t') = (Ts' + c^y, γ₀(kt' + m + kϑ))` for `p = (c^x, c^y, m, ϑ)`. -/
def stdN (T : ℝ) (γ : S1 → RN N) (k : ℤ) (p : Par4) (z : HalfN) : Tgt N :=
  (T * z.1 + p.2.1, γ (k • z.2 + (p.2.2.1 : S1) + k • (p.2.2.2 : S1)))

end Std

/-! ## 3. Points of the middle circles, and values at them -/

section Mid

/-- The point `(R/2, t)`. -/
def midP {R : ℝ} (hR : 0 ≤ R) (t : S1) : HalfP := (⟨R / 2, mem_Ici.2 (by linarith)⟩, t)

/-- The point `(-R/2, t)`. -/
def midN {R : ℝ} (hR : 0 ≤ R) (t : S1) : HalfN := (⟨-(R / 2), mem_Iic.2 (by linarith)⟩, t)

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma glLength_nonneg' {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 4) : 0 ≤ glLength a := by
  linarith [three_lt_half ha0 ha]

/-- **The middle value** `½ [h^x(R/2, t) + h^y(-R/2, t - ϑ(a))]`. -/
def midVal {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 4) (h : (orbitSc N δ h0 hmono) 0) (t : S1) : Tgt N :=
  (1 / 2 : ℝ) • (valP h (midP (glLength_nonneg' ha0 ha) t) +
    valN h (midN (glLength_nonneg' ha0 ha) (t - (glTwist a : S1))))

lemma continuous_valP (h : (orbitSc N δ h0 hmono) 0) : Continuous (valP h) :=
  continuous_ofCrd.comp (continuous_pi fun _ => continuous_restrC _ _ _)

lemma continuous_valN (h : (orbitSc N δ h0 hmono) 0) : Continuous (valN h) :=
  continuous_ofCrd.comp (continuous_pi fun _ => continuous_restrC _ _ _)

lemma continuous_midVal {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 4) (h : (orbitSc N δ h0 hmono) 0) :
    Continuous (midVal ha0 ha h) :=
  (((continuous_valP h).comp (continuous_const.prodMk continuous_id)).add
    ((continuous_valN h).comp (continuous_const.prodMk (continuous_id.sub continuous_const)))).const_smul (1 / 2 : ℝ)

/-- The continuous representatives as functions on `ℝ²`. -/
lemma repC_periodic {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) (u : H k hd) :
    Continuous (fun x : ℝ × ℝ => repC hk u (x.1, (x.2 : S1))) ∧
      (∀ s t : ℝ, repC hk u (s, ((t + 1 : ℝ) : S1)) = repC hk u (s, (t : S1))) ∧
      valCLM k hd u =ᵐ[cyl] fun x : ℝ × ℝ => repC hk u (x.1, (x.2 : S1)) :=
  ⟨(continuous_repC hk u).comp (continuous_fst.prodMk (continuous_coeCircle.comp continuous_snd)),
    fun s t => by rw [coeCircle_add_one], repC_ae hk u⟩

variable (δ h0 hmono) in
/-- **The middle curve** `e = ½ [h̄^x(R/2, ·) + h̄^y(-R/2, · - ϑ(a))] ∈ C⁰(S¹, ℝᴺ)`, `0` at `a = 0`. -/
def avgCurve (a : ℂ) (h : (orbitSc N δ h0 hmono) 0) : C(S1, RN N) :=
  midCurve 3 δ h0 hmono (by norm_num) (tgtMap N) a (unswapSc N δ h0 hmono 0 h)

variable (δ h0 hmono) in
/-- **The shift** `ε₁ = ½ ∮ [b^x(R/2, t) + b^y(-R/2, t)] dt` of the first component, `0` at `a = 0`. -/
def avgShift (a : ℂ) (h : (orbitSc N δ h0 hmono) 0) : ℝ :=
  firstShift 3 δ h0 hmono (by norm_num) a 0 (h none)

theorem avgCurve_apply {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 4) (h : (orbitSc N δ h0 hmono) 0) (t : S1) :
    avgCurve δ h0 hmono a h t = (midVal ha0 ha h t).2 := by
  obtain ⟨u, v, rfl⟩ := exists_reps h
  obtain ⟨t, rfl⟩ := coeCircle_surj t
  have h1 := fun i => repC_periodic (two_le_three_add 0) (u i)
  have h2 := fun i => repC_periodic (two_le_three_add 0) (v i)
  refine (midCurve_coe (ℓ := 3) (h0 := h0) (hmono := hmono) (hℓ := by norm_num) (tgtMap N) ha0 (by linarith) u v
    (fun i => (h1 i).1) (fun i => (h2 i).1) (fun i => (h1 i).2.1) (fun i => (h2 i).2.1) (fun i => (h1 i).2.2)
    (fun i => (h2 i).2.2) t).trans ?_
  rw [tgtMap_apply]
  refine congrArg Prod.snd (crd_ext fun i => ?_)
  rw [crd_ofCrd, midVal, crd_smul, crd_add, valP_mk, valN_mk]
  simp only [midP, midN, AddCircle.coe_sub]

theorem avgShift_eq {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 4) (h : (orbitSc N δ h0 hmono) 0) :
    avgShift δ h0 hmono a h = ∫ t in (0 : ℝ)..1, (midVal ha0 ha h (t : S1)).1 := by
  obtain ⟨u, v, rfl⟩ := exists_reps h
  have h1 := repC_periodic (two_le_three_add 0) (u none)
  have h2 := repC_periodic (two_le_three_add 0) (v none)
  have e1 : ∀ t : ℝ, _ := fun t => trX_coe (ℓ := 3) (h0 := h0) (hmono := hmono) (hℓ := by norm_num) ha0
    (by linarith) 0 (u none) h1.1 h1.2.1 h1.2.2 t
  have e2 : ∀ t : ℝ, _ := fun t => trY_coe (ℓ := 3) (h0 := h0) (hmono := hmono) (hℓ := by norm_num) ha0
    (by linarith) 0 (v none) h2.1 h2.2.1 h2.2.2 t
  refine (firstShift_apply a 0 _).trans ((congrArg₂ (fun p q : ℝ => 1 / 2 * (p + q)) ((loopAvg_apply 0 _).trans
    (intervalIntegral.integral_congr fun t _ => e1 t)) ((loopAvg_apply 0 _).trans
    (intervalIntegral.integral_congr fun t _ => e2 t))).trans ?_)
  have c1 : Continuous fun t : ℝ => repC (two_le_three_add 0) (u none) (glLength a / 2, (t : S1)) :=
    h1.1.comp (continuous_const.prodMk continuous_id)
  have c2 : Continuous fun t : ℝ => repC (two_le_three_add 0) (v none) (-(glLength a / 2), ((t - glTwist a : ℝ) : S1)) :=
    h2.1.comp (continuous_const.prodMk (continuous_id.sub continuous_const))
  rw [← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have h3 : ∀ p : Tgt N, p.1 = crd none p := fun _ => rfl
  simp only
  rw [h3, midVal, crd_smul, crd_add, valP_mk, valN_mk]
  simp only [midP, midN, AddCircle.coe_sub]

@[simp] lemma avgCurve_zero (h : (orbitSc N δ h0 hmono) 0) : avgCurve δ h0 hmono 0 h = 0 := midCurve_zero _ _

@[simp] lemma avgShift_zero (h : (orbitSc N δ h0 hmono) 0) : avgShift δ h0 hmono 0 h = 0 := firstShift_zero 0 _

end Mid

/-! ## 4. The values of `β_{-2} · ⊕_a(h)` -/

section Glue

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- `⊕_a(h) = β(s - R/2) h^x(s,t) + β(-(s - R/2)) h^y(s - R, t - ϑ(a))` for `0 ≤ s ≤ R`. -/
def glueVal (β : ℝ → ℝ) (a : ℂ) (h : (orbitSc N δ h0 hmono) 0) (z : HalfP) (hz : z.1.1 ≤ glLength a) : Tgt N :=
  β (z.1.1 - glLength a / 2) • valP h z +
    β (-(z.1.1 - glLength a / 2)) • valN h (lowPt (glLength a) (glTwist a : S1) z hz)

variable {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 4) (h : (orbitSc N δ h0 hmono) 0)

lemma glueVal_mk (u v : Option (Fin N) → H (3 + 0) (δ_nonneg δ h0 hmono 0)) (z : HalfP) (hz : z.1.1 ≤ glLength a)
    (i : Option (Fin N)) : crd i (glueVal β a (swapSc N δ h0 hmono 0 (pairMk 0 u v)) z hz) =
      repC (two_le_three_add 0) (plusRep hβ (glLength a) (glTwist a) (u i) (v i)) (z.1.1, z.2) := by
  rw [repC_plusRep, glueVal, crd_add, crd_smul, crd_smul, valP_mk, valN_mk, one_sub_β hβ]
  rfl

include ha0 ha in
theorem valP_gluSc_apply (z : HalfP) : valP (gluSc N δ h0 hmono hβ a 0 h) z =
    if hz : z.1.1 ≤ glLength a then β (z.1.1 - glLength a / 2 - 2) • glueVal β a h z hz else 0 := by
  obtain ⟨u, v, rfl⟩ := exists_reps h
  rw [gluSc_eq_cutPair hβ ha0 ha]
  exact valP_cutPair hβ ha0 ha (g := glueVal β a _) (glueVal_mk hβ u v) z

include ha0 ha in
theorem valN_gluSc_apply (z : HalfN) : valN (gluSc N δ h0 hmono hβ a 0 h) z =
    if hz : -glLength a ≤ z.1.1 then β (-z.1.1 - glLength a / 2 - 2) •
      glueVal β a h (upPt (glLength a) (glTwist a : S1) z hz) (upPt_le hz) else 0 := by
  obtain ⟨u, v, rfl⟩ := exists_reps h
  rw [gluSc_eq_cutPair hβ ha0 ha]
  exact valN_cutPair hβ ha0 ha (g := glueVal β a _) (glueVal_mk hβ u v) z

end Glue

/-! ## 5. The averaged standard map and the difference `𝒟` -/

section Diff

variable {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)
  {γ : C(S1, RN N)} {A : AveragingCoordinate γ} {ε : ℝ} (hγ : ContDiff ℝ ∞ fun t : ℝ => γ t) (hε : A.GoodRadius ε) (k : ℤ)

/-- **The phase shift** `Δ`, for `|e| ≤ ε/2` the difference `d(γ₀(k · + m) + e) - m`. -/
def avgPhase (a : ℂ) (m : ℝ) (h : (orbitSc N δ h0 hmono) 0) : ℝ :=
  phaseShift A hε.1 k (m : S1) (avgCurve δ h0 hmono a h)

/-- **The averaged standard map** in the coordinates: `(c^x + ε₁, c^y + ε₁, m + Δ, ϑ)`. -/
def avgPar (a : ℂ) (p : Par4) (h : (orbitSc N δ h0 hmono) 0) : Par4 :=
  (p.1 + avgShift δ h0 hmono a h, p.2.1 + avgShift δ h0 hmono a h, p.2.2.1 + avgPhase hε k a p.2.2.1 h, p.2.2.2)

variable (N δ h0 hmono) in
/-- `(b^x, b^y) ↦ ((b^x, 0), (b^y, 0))`. -/
def firstOp : ScOperator (scFHat 3 δ h0 hmono) (orbitSc N δ h0 hmono) := piOp fun i => match i with
  | none => ScOperator.id _
  | some _ => ScOperator.zeroOp _ _

/-- **The pair `𝒟`** (Notes II, (3.27)): the first components are `-ε₁ β(s - R/2 - 2)`, `-ε₁ β(-s' - R/2 - 2)`, the others the maps
`k^x`, `k^y`. -/
def diffTerm (a : ℂ) (p : Par4) (h : (orbitSc N δ h0 hmono) 0) : (orbitSc N δ h0 hmono) 0 :=
  firstOp N δ h0 hmono 0 (firstP 3 3 δ h0 hmono (by norm_num) hβ a 0 (h none), firstN 3 3 δ h0 hmono (by norm_num) hβ a 0 (h none)) +
    swapSc N δ h0 hmono 0
      (diffP 3 3 δ h0 hmono (by norm_num) (by norm_num) hβ hγ hε k (tgtMap N) (tgtForm N) a p.2.2.1 (unswapSc N δ h0 hmono 0 h),
        diffN 3 3 δ h0 hmono (by norm_num) (by norm_num) hβ hγ hε k (tgtMap N) (tgtForm N) a p.2.2.1
          (p.2.2.1 + k * p.2.2.2) (unswapSc N δ h0 hmono 0 h))

@[simp] lemma avgPhase_zero (m : ℝ) (h : (orbitSc N δ h0 hmono) 0) : avgPhase hε k 0 m h = 0 := by
  rw [avgPhase, avgCurve_zero, phaseShift_zero]

@[simp] lemma avgPar_zero (p : Par4) (h : (orbitSc N δ h0 hmono) 0) : avgPar hε k 0 p h = p := by
  simp [avgPar]

theorem diffTerm_zero (p : Par4) (h : (orbitSc N δ h0 hmono) 0) : diffTerm hβ hγ hε k 0 p h = 0 := by
  have e0 : firstShift 3 δ h0 hmono (by norm_num) 0 0 (h none) = 0 := firstShift_zero 0 _
  have h1 : (firstP 3 3 δ h0 hmono (by norm_num) hβ 0 0 (h none), firstN 3 3 δ h0 hmono (by norm_num) hβ 0 0 (h none)) =
      (0 : (scFHat 3 δ h0 hmono) 0) := by
    refine Prod.ext ?_ ?_
    · refine (firstP_apply hβ 0 (h none)).trans ?_
      rw [e0]; exact (congrArg _ (neg_zero : -(0 : ℝ) = 0)).trans (map_zero _)
    · refine (firstN_apply hβ 0 (h none)).trans ?_
      rw [e0]; exact (congrArg _ (neg_zero : -(0 : ℝ) = 0)).trans (map_zero _)
  rw [diffTerm, h1, diffP_zero, diffN_zero, map_zero, zero_add]
  exact map_zero _

/-! ### The values of `𝒟` -/

lemma valP_add_sc (w w' : (orbitSc N δ h0 hmono) 0) (z : HalfP) : valP (w + w') z = valP w z + valP w' z :=
  crd_ext fun i => by
    rw [crd_add, valP, valP, valP, crd_ofCrd, crd_ofCrd, crd_ofCrd]
    exact congrFun (congrArg Subtype.val (map_add (fnEquiv (modP δ h0 hmono) halfPos 0 (two_le_three_add 0)) (w i).1
      (w' i).1)) z

lemma valN_add_sc (w w' : (orbitSc N δ h0 hmono) 0) (z : HalfN) : valN (w + w') z = valN w z + valN w' z :=
  crd_ext fun i => by
    rw [crd_add, valN, valN, valN, crd_ofCrd, crd_ofCrd, crd_ofCrd]
    exact congrFun (congrArg Subtype.val (map_add (fnEquiv (modN δ h0 hmono) halfNeg 0 (two_le_three_add 0)) (w i).2
      (w' i).2)) z

/-- The continuous values from the values almost everywhere. -/
lemma fnC_eq_of_ae {I J : Set ℝ} (hI : HalfSet I J) {E : ScBanach} (M : SobModel I E) (hk : 2 ≤ M.k 0) (w : E 0)
    {G : J × S1 → ℝ} (hG : Continuous G)
    (h : ∀ᵐ y ∂cyl, ∀ hy : y.1 ∈ I, M.fn (m := 0) w y = G (⟨y.1, hI.sub hy⟩, (y.2 : S1))) : fnC J M hk w = G := by
  refine hI.eq_of_ae (continuous_restrC _ hk _) hG ?_
  filter_upwards [h, repC_ae hk (M.lift w)] with y h1 h2 hy
  exact h2.symm.trans (h1 hy)

lemma fnC_zeroP (z : HalfP) : fnC (Ici 0) (modP δ h0 hmono) (two_le_three_add 0) (0 : (scHalfPosOff 3 δ h0 hmono) 0) z = 0 :=
  congrFun (congrArg Subtype.val (map_zero (fnEquiv (modP δ h0 hmono) halfPos 0 (two_le_three_add 0)))) z

lemma fnC_zeroN (z : HalfN) : fnC (Iic 0) (modN δ h0 hmono) (two_le_three_add 0) (0 : (scHalfNegOff 3 δ h0 hmono) 0) z = 0 :=
  congrFun (congrArg Subtype.val (map_zero (fnEquiv (modN δ h0 hmono) halfNeg 0 (two_le_three_add 0)))) z

include hγ in
/-- **The values of `𝒟` on `ℝ⁺ × S¹`**: `β(s - R/2 - 2)(q^x - p^x)`. -/
theorem valP_diffTerm (T : ℝ) (a : ℂ) (p : Par4) (h : (orbitSc N δ h0 hmono) 0) (z : HalfP) :
    valP (diffTerm hβ hγ hε k a p h) z = β (z.1.1 - glLength a / 2 - 2) •
      (stdP T γ k p z - stdP T γ k (avgPar hε k a p h) z) := by
  have hb : Continuous fun z : HalfP => β (z.1.1 - glLength a / 2 - 2) :=
    hβ.smooth.continuous.comp (((continuous_subtype_val.comp continuous_fst).sub continuous_const).sub continuous_const)
  rw [diffTerm, valP_add_sc]
  refine crd_ext fun i => ?_
  rw [crd_add, crd_smul, crd_sub, valP, crd_ofCrd, valP, crd_ofCrd]
  have h2 := congrFun (fnC_eq_of_ae halfPos (modP δ h0 hmono) (two_le_three_add 0) _
    (G := fun z : HalfP => β (z.1.1 - glLength a / 2 - 2) * tgtForm N i (γ (k • z.2 + (p.2.2.1 : S1)) -
      γ (k • z.2 + ((p.2.2.1 + avgPhase hε k a p.2.2.1 h : ℝ) : S1))))
    (hb.mul ((tgtForm N i).continuous.comp (by fun_prop)))
    (fn_diffP (ℓ := 3) (ℓ' := 3) (h0 := h0) (hmono := hmono) (hℓ := by norm_num) (hℓ' := by norm_num) hβ hγ hε k (tgtMap N)
      (tgtForm N) a p.2.2.1 (unswapSc N δ h0 hmono 0 h) i)) z
  refine (congrArg₂ (· + ·) rfl h2).trans ?_
  cases i with
  | none =>
    have h1 := congrFun (fnC_eq_of_ae halfPos (modP δ h0 hmono) (two_le_three_add 0) (firstP 3 3 δ h0 hmono (by norm_num) hβ a 0 (h none))
      (G := fun z : HalfP => β (z.1.1 - glLength a / 2 - 2) * (-avgShift δ h0 hmono a h)) (hb.mul continuous_const)
      ((fn_stepP (ℓ := 3) (h0 := h0) (hmono := hmono) (isStep_β2 hβ) (glLength a / 2) (-avgShift δ h0 hmono a h)).mono
        fun y hy hy' => (congrArg (fun w => (posModel 3 δ h0 hmono).fn (m := 0) w y) (firstP_apply hβ a (h none))).trans
          (hy hy'))) z
    refine (congrArg₂ (· + ·) h1 rfl).trans ?_
    change β _ * -avgShift δ h0 hmono a h + β _ * 0 = β _ * ((T * z.1 + p.1) - (T * z.1 + (p.1 + avgShift δ h0 hmono a h)))
    ring
  | some i =>
    refine (congrArg₂ (· + ·) (fnC_zeroP z) rfl).trans ((zero_add _).trans ?_)
    exact congrArg _ (map_sub (tgtForm N (some i)) _ _)

include hγ in
/-- **The values of `𝒟` on `ℝ⁻ × S¹`**: `β(-s' - R/2 - 2)(q^y - p^y)`. -/
theorem valN_diffTerm (T : ℝ) (a : ℂ) (p : Par4) (h : (orbitSc N δ h0 hmono) 0) (z : HalfN) :
    valN (diffTerm hβ hγ hε k a p h) z = β (-z.1.1 - glLength a / 2 - 2) •
      (stdN T γ k p z - stdN T γ k (avgPar hε k a p h) z) := by
  have hb : Continuous fun z : HalfN => β (-z.1.1 - glLength a / 2 - 2) :=
    hβ.smooth.continuous.comp (((continuous_subtype_val.comp continuous_fst).neg.sub continuous_const).sub continuous_const)
  rw [diffTerm, valN_add_sc]
  refine crd_ext fun i => ?_
  rw [crd_add, crd_smul, crd_sub, valN, crd_ofCrd, valN, crd_ofCrd]
  have h2 := congrFun (fnC_eq_of_ae halfNeg (modN δ h0 hmono) (two_le_three_add 0) _
    (G := fun z : HalfN => β (-z.1.1 - glLength a / 2 - 2) * tgtForm N i (γ (k • z.2 + ((p.2.2.1 + k * p.2.2.2 : ℝ) : S1)) -
      γ (k • z.2 + ((p.2.2.1 + k * p.2.2.2 + avgPhase hε k a p.2.2.1 h : ℝ) : S1))))
    (hb.mul ((tgtForm N i).continuous.comp (by fun_prop)))
    (fn_diffN (ℓ := 3) (ℓ' := 3) (h0 := h0) (hmono := hmono) (hℓ := by norm_num) (hℓ' := by norm_num) hβ hγ hε k (tgtMap N)
      (tgtForm N) a p.2.2.1 (p.2.2.1 + k * p.2.2.2) (unswapSc N δ h0 hmono 0 h) i)) z
  refine (congrArg₂ (· + ·) rfl h2).trans ?_
  have e1 : ((p.2.2.1 + k * p.2.2.2 : ℝ) : S1) = (p.2.2.1 : S1) + k • (p.2.2.2 : S1) := by
    rw [add_comm, coe_mul_add, add_comm]
  have e2 : ((p.2.2.1 + k * p.2.2.2 + avgPhase hε k a p.2.2.1 h : ℝ) : S1) =
      ((p.2.2.1 + avgPhase hε k a p.2.2.1 h : ℝ) : S1) + k • (p.2.2.2 : S1) := by
    rw [AddCircle.coe_add, e1, AddCircle.coe_add]; abel
  simp only [e1, e2]
  cases i with
  | none =>
    have h1 := congrFun (fnC_eq_of_ae halfNeg (modN δ h0 hmono) (two_le_three_add 0) (firstN 3 3 δ h0 hmono (by norm_num) hβ a 0 (h none))
      (G := fun z : HalfN => β (-z.1.1 - glLength a / 2 - 2) * (-avgShift δ h0 hmono a h)) (hb.mul continuous_const)
      ((fn_stepN (ℓ := 3) (h0 := h0) (hmono := hmono) (isStep_β2 hβ) (glLength a / 2) (-avgShift δ h0 hmono a h)).mono
        fun y hy hy' => (congrArg (fun w => (negModel 3 δ h0 hmono).fn (m := 0) w y) (firstN_apply hβ a (h none))).trans
          (hy hy'))) z
    refine (congrArg₂ (· + ·) h1 rfl).trans ?_
    change β _ * -avgShift δ h0 hmono a h + β _ * 0 = β _ * ((T * z.1 + p.2.1) - (T * z.1 + (p.2.1 + avgShift δ h0 hmono a h)))
    ring
  | some i =>
    refine (congrArg₂ (· + ·) (fnC_zeroN z) rfl).trans ((zero_add _).trans ?_)
    refine (congrArg _ (map_sub (tgtForm N (some i)) _ _)).trans ?_
    simp only [← add_assoc]
    rfl

/-! ### Sc-smoothness -/

section Smooth

variable {E : ScBanach} {U : Set (E 0)} (hU : IsScDomain E U) {α : E 0 → ℂ} {π : E 0 → Par4}
  {η : E 0 → (orbitSc N δ h0 hmono) 0}
  (hα : IsScSmooth (E := E) (F := ScBanach.const ℂ) U α) (hαB : ∀ x ∈ U, ‖α x‖ < 1 / 4)
  (hπ : IsScSmooth (E := E) (F := ScBanach.const Par4) U π)
  (hη : IsScSmooth (E := E) (F := orbitSc N δ h0 hmono) U η)

include hU hπ in
lemma isScSmooth_par_comp {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {f : Par4 → W}
    (hf : ContDiff ℝ ∞ f) : IsScSmooth (E := E) (F := ScBanach.const W) U fun x => f (π x) :=
  IsScSmooth.comp hU (isScDomain_univ _)
    (IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) hf.contDiffOn :
      IsScSmooth (E := ScBanach.const Par4) (F := ScBanach.const W) univ f) hπ fun _ _ => mem_univ _

include hU hη in
lemma isScSmooth_op_comp {F : ScBanach} (S : ScOperator (orbitSc N δ h0 hmono) F) :
    IsScSmooth (E := E) (F := F) U fun x => S 0 (η x) :=
  IsScSmooth.comp hU (isScDomain_univ _) (S.isScSmooth (isScDomain_univ _)) hη fun _ _ => mem_univ _

include hU hα hαB hη in
/-- `ε₁` is sc-smooth. -/
theorem isScSmooth_avgShift : IsScSmooth (E := E) (F := ScBanach.const ℝ) U
    fun x => avgShift δ h0 hmono (α x) (η x) :=
  isScSmooth_family_comp hU Metric.isOpen_ball (fun n => isScFam_firstShift n) hα
    (isScSmooth_op_comp hU hη (projOp (fun _ => scFHat 3 δ h0 hmono) none)) fun x hx => by
      simpa using (hαB x hx).trans (by norm_num)

include hβ hγ hU hα hαB hπ hη in
/-- `Δ` is sc-smooth. -/
theorem isScSmooth_avgPhase : IsScSmooth (E := E) (F := ScBanach.const ℝ) U
    fun x => avgPhase hε k (α x) (π x).2.2.1 (η x) :=
  isScSmooth_phaseShift hβ hU hα hαB
    (isScSmooth_par_comp hU hπ (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))
    (isScSmooth_op_comp hU hη (unswapSc N δ h0 hmono)) hγ hε k (tgtMap N)

include hβ hγ hU hα hαB hπ hη in
/-- **The averaged standard map is sc-smooth** (Notes II, Proposition 3.46, in coordinates). -/
theorem isScSmooth_avgPar : IsScSmooth (E := E) (F := ScBanach.const Par4) U
    fun x => avgPar hε k (α x) (π x) (η x) := by
  have h1 := isScSmooth_avgShift hU hα hαB hη
  have h2 := isScSmooth_avgPhase hβ hγ hε k hU hα hαB hπ hη
  let L₁ : ℝ →L[ℝ] Par4 := (ContinuousLinearMap.id ℝ ℝ).prod ((ContinuousLinearMap.id ℝ ℝ).prod 0)
  let L₂ : ℝ →L[ℝ] Par4 := ContinuousLinearMap.prod 0 (ContinuousLinearMap.prod 0 ((ContinuousLinearMap.id ℝ ℝ).prod 0))
  have hL : ∀ (L : ℝ →L[ℝ] Par4) {f : E 0 → ℝ}, IsScSmooth (E := E) (F := ScBanach.const ℝ) U f →
      IsScSmooth (E := E) (F := ScBanach.const Par4) U fun x => L (f x) := fun L f hf =>
    IsScSmooth.comp hU (isScDomain_univ _)
      (IsScSmooth.of_contDiffOn_finiteDimensional (isScDomain_univ _) L.contDiff.contDiffOn :
        IsScSmooth (E := ScBanach.const ℝ) (F := ScBanach.const Par4) univ L) hf fun _ _ => mem_univ _
  refine ((hπ.add hU (hL L₁ h1)).add hU (hL L₂ h2)).congr hU fun x _ => ?_
  change π x + L₁ _ + L₂ _ = _
  simp [L₁, L₂, avgPar, Prod.ext_iff]

include hU hα hαB hπ hη in
/-- **The pair `𝒟` is sc-smooth** (Notes II, Proposition 3.48, in coordinates). -/
theorem isScSmooth_diffTerm (hδ : 0 < δ 0) : IsScSmooth (E := E) (F := orbitSc N δ h0 hmono) U
    fun x => diffTerm hβ hγ hε k (α x) (π x) (η x) := by
  have q := isScSmooth_op_comp hU hη (projOp (fun _ => scFHat 3 δ h0 hmono) none)
  have hB : ∀ x ∈ U, α x ∈ Metric.ball (0 : ℂ) (1 / 2) := fun x hx => by
    simpa using (hαB x hx).trans (by norm_num)
  have p1 := isScSmooth_family_comp hU Metric.isOpen_ball
    (fun n => isScFam_firstP (ℓ := 3) (ℓ' := 3) (h0 := h0) (hmono := hmono) (hℓ := by norm_num) hβ hδ n) hα q hB
  have p2 := isScSmooth_family_comp hU Metric.isOpen_ball
    (fun n => isScFam_firstN (ℓ := 3) (ℓ' := 3) (h0 := h0) (hmono := hmono) (hℓ := by norm_num) hβ hδ n) hα q hB
  have hm : IsScSmooth (E := E) (F := ScBanach.const ℝ) U fun x => (π x).2.2.1 :=
    isScSmooth_par_comp hU hπ (contDiff_fst.comp (contDiff_snd.comp contDiff_snd))
  have hn : IsScSmooth (E := E) (F := ScBanach.const ℝ) U fun x => (π x).2.2.1 + k * (π x).2.2.2 :=
    isScSmooth_par_comp hU hπ (f := fun p => p.2.2.1 + k * p.2.2.2) (by fun_prop)
  have hu := isScSmooth_op_comp hU hη (unswapSc N δ h0 hmono)
  have p3 := isScSmooth_diffP (ℓ := 3) (ℓ' := 3) (hℓ := by norm_num) (hℓ' := by norm_num) hβ hU hα hαB hm hu hδ hγ hε k
    (tgtMap N) (tgtForm N)
  have p4 := isScSmooth_diffN (ℓ := 3) (ℓ' := 3) (hℓ := by norm_num) (hℓ' := by norm_num) hβ hU hα hαB hm hn hu hδ hγ hε k
    (tgtMap N) (tgtForm N)
  exact IsScSmooth.add hU
    (IsScSmooth.comp hU (isScDomain_univ _) ((firstOp N δ h0 hmono).isScSmooth (isScDomain_univ _)) (p1.scPair hU p2)
      fun _ _ => mem_univ _)
    (IsScSmooth.comp hU (isScDomain_univ _) ((swapSc N δ h0 hmono).isScSmooth (isScDomain_univ _)) (p3.scPair hU p4)
      fun _ _ => mem_univ _)

end Smooth

end Diff

end SFT
