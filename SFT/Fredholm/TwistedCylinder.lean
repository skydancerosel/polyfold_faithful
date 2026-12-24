import SFT.Fredholm.MapIndexWeights
import SFT.Index.OrbitIndexExample

/-!
# An example with a relative first Chern number different from zero

The term `2 c₁(v^* ξ; φ₊, φ₋)` in the index formula of `SFT.Fredholm.MapIndexWeights` (Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*,
Proposition 1.7.1) depends on the special coordinates `φ_±` at the two ends.  If `φ` are special coordinates for a periodic orbit `P` of covering number `k`, and
`U` is a loop of unitary maps, then `φ^U`, `(φ^U)⁻¹(t, z) = φ⁻¹(t, U(t) z)`, are special coordinates for the same orbit.  For the trivial cylinder over `P` with `φ`
at the negative end and `φ^U` at the positive end the relative Chern number is `k μ_M(U)`.

* `SpecialCoord.twist`: `φ^U`; `twist_loop`, `twist_D`.
* `twCyl`, **`twCyl_chern`**: the trivial cylinder, `c₁ = k μ_M(U)`.
* **`exists_chern`**: for every periodic orbit and `l ∈ ℤ` there are special coordinates such that `c₁ = l k (n - 1)`; `dim Q = 2n - 1`.
* **`ellipsoid_chern`**: on the ellipsoids `E(1, b)` every integer is the relative Chern number of a trivial cylinder.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module MeasureTheory
open scoped Manifold RealInnerProductSpace ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.Neck SFT.Orbit SFT.Filler

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {P : PeriodicOrbit E Q}

/-! ### Twisted coordinates -/

section Twist

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : ComplexStr F} (φ : SpecialCoord J J₀) (U : UnitaryLoop J₀)

/-- The homeomorphism `(t, z) ↦ (t, U(t)⁻¹ z)` of `S¹ × F`. -/
def twHomeo : S¹ × F ≃ₜ S¹ × F where
  toFun x := (x.1, U.inv.U x.1 x.2)
  invFun x := (x.1, U.U x.1 x.2)
  left_inv _ := Prod.ext rfl (U.apply_inv _ _)
  right_inv _ := Prod.ext rfl (U.inv_apply _ _)
  continuous_toFun := continuous_fst.prodMk ((U.inv.U.continuous.comp continuous_fst).clm_apply continuous_snd)
  continuous_invFun := continuous_fst.prodMk ((U.U.continuous.comp continuous_fst).clm_apply continuous_snd)

/-- `(t, z) ↦ (t, U(t) z)` on `ℝ × F`. -/
def twR (y : ℝ × F) : ℝ × F := (y.1, U.U (y.1 : S¹) y.2)

variable {U} (hU : U.IsSmooth)

include hU in
theorem contDiff_twR : ContDiff ℝ ∞ (twR U) := contDiff_fst.prodMk ((hU.comp contDiff_fst).clm_apply contDiff_snd)

/-- The derivative of `(t, z) ↦ (t, U(t) z)`. -/
def twD (U : UnitaryLoop J₀) (y : ℝ × F) : ℝ × F →L[ℝ] ℝ × F :=
  (ContinuousLinearMap.fst ℝ ℝ F).prod ((U.U (y.1 : S¹)).comp (ContinuousLinearMap.snd ℝ ℝ F) + (ContinuousLinearMap.fst ℝ ℝ F).smulRight (U.der y.1 y.2))

theorem twD_apply (y v : ℝ × F) : twD U y v = (v.1, U.U (y.1 : S¹) v.2 + v.1 • U.der y.1 y.2) := rfl

include hU in
theorem hasFDerivAt_twR (y : ℝ × F) : HasFDerivAt (twR U) (twD U y) y := by
  have h1 : HasFDerivAt (fun y : ℝ × F => U.U (y.1 : S¹)) _ y := (hU.hasDerivAt y.1).hasFDerivAt.comp y hasFDerivAt_fst
  refine (hasFDerivAt_fst.prodMk (h1.clm_apply hasFDerivAt_snd)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  refine Prod.ext rfl ?_
  rw [twD_apply]; simp

theorem bijective_twD (y : ℝ × F) : Bijective (twD U y) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    rw [twD_apply] at hv
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
    have h1' : v.1 = 0 := h1
    simp only [h1', zero_smul, add_zero] at h2
    exact Prod.ext h1' (U.injective _ (h2.trans (map_zero _).symm))
  · intro w
    refine ⟨(w.1, U.inv.U (y.1 : S¹) (w.2 - w.1 • U.der y.1 y.2)), ?_⟩
    rw [twD_apply]; simp only [U.apply_inv, sub_add_cancel]

theorem twR_axis (t : ℝ) : twR U (t, 0) = (t, 0) := Prod.ext rfl (map_zero _)

theorem twD_axis (t : ℝ) (v : F) : twD U (t, 0) (0, v) = (0, U.U (t : S¹) v) := by rw [twD_apply]; simp

/-- The map `φ` followed by `(t, z) ↦ (t, U(t)⁻¹ z)`. -/
def twMapQ (U : UnitaryLoop J₀) : OpenPartialHomeomorph Q (S¹ × F) := φ.φ.transHomeomorph (twHomeo U)

theorem liftMap_twMapQ (y : ℝ × F) : liftMap (twMapQ φ U) y = φ.lift (twR U y) := rfl

theorem mem_twMapQ {y : ℝ × F} : covMap y ∈ (twMapQ φ U).target ↔ twR U y ∈ φ.dom := Iff.rfl

include hU in
theorem liftD_twMapQ {y : ℝ × F} (hy : twR U y ∈ φ.dom) : liftD E (twMapQ φ U) y = (φ.D (twR U y)).comp (twD U y) :=
  (HasMFDerivAt.comp y (φ.hasMFDerivAt hy) (hasFDerivAt_twR hU y).hasMFDerivAt).mfderiv

include hU in
theorem liftD_axis (t : ℝ) (v : F) : liftD E (twMapQ φ U) (t, 0) (0, v) = φ.D (t, 0) (0, U.U (t : S¹) v) := by
  rw [liftD_twMapQ φ hU (by rw [twR_axis]; exact φ.axis_mem t), ContinuousLinearMap.comp_apply, twD_axis, twR_axis]

theorem twMapQ_axis (t : ℝ) : (twMapQ φ U).symm ((t : S¹), 0) = φ.φ.symm ((t : S¹), 0) := by
  have h := liftMap_twMapQ (U := U) φ (t, 0)
  rw [twR_axis] at h; exact h

/-- **The coordinates `φ^U`**, `(φ^U)⁻¹(t, z) = φ⁻¹(t, U(t) z)`. -/
def SpecialCoord.twist : SpecialCoord J J₀ where
  φ := twMapQ φ U
  axis t := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
    refine (mem_twMapQ (U := U) φ (y := (t, 0))).2 ?_
    rw [twR_axis]; exact φ.axis_mem t
  smooth y hy := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, ℝ × F) ∞ (twR U) y := (contDiff_twR hU).contMDiff.contMDiffAt
    exact ContMDiffAt.comp (g := φ.lift) (f := twR U) y (φ.lift_smooth ((mem_twMapQ φ).1 hy)) h1
  bij y hy := by
    rw [liftD_twMapQ φ hU ((mem_twMapQ φ).1 hy)]
    exact (φ.bij _ ((mem_twMapQ φ).1 hy)).comp (bijective_twD y)
  xi t v := by rw [liftD_axis φ hU, twMapQ_axis]; exact φ.xi _ _
  complex t v := by
    rw [liftD_axis φ hU, liftD_axis φ hU, twMapQ_axis, U.complex]; exact φ.complex _ _
  isom t v w := by
    rw [liftD_axis φ hU, liftD_axis φ hU, twMapQ_axis]; exact (φ.isom _ _ _).trans (U.isom _ _ _)

theorem SpecialCoord.twist_loop : (φ.twist hU).loop = φ.loop := funext fun t => by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  exact twMapQ_axis φ t

theorem SpecialCoord.twist_D (t : ℝ) (v : F) : (φ.twist hU).D (t, 0) (0, v) = φ.D (t, 0) (0, U.U (t : S¹) v) := liftD_axis φ hU t v

theorem SpecialCoord.IsFor.twist {φ : SpecialCoord J J₀} (hφ : φ.IsFor P) : (φ.twist hU).IsFor P := by
  obtain ⟨γ, h1, h2⟩ := hφ
  exact ⟨γ, h1, (φ.twist_loop hU).trans h2⟩

include hU in
theorem UnitaryLoop.IsSmooth.cover (k : ℕ) : (U.cover k).IsSmooth := by
  have h : (fun t : ℝ => (U.cover k).U (t : S¹)) = fun t : ℝ => U.U ((k * t : ℝ) : S¹) := funext fun t => by
    change U.U (k • (t : S¹)) = _
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul]
  rw [UnitaryLoop.IsSmooth, h]
  exact hU.comp (contDiff_const.mul contDiff_id)

end Twist

namespace Fredholm

variable [T2Space Q] {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {δm δp : ℕ → ℝ} {φ : StdCoord J} {U : UnitaryLoop (stdCS (n - 1))} (hU : U.IsSmooth)

/-- **The trivial cylinder** `(T s, γ(k t))` with the coordinates `φ` at the negative and `φ^U` at the positive end. -/
def twCyl (hΦ : IsProperEmbedding E Φ) (hm : ∀ m, 0 < δm m) (hp : ∀ m, 0 < δp m) (φ : StdCoord J) (hU : U.IsSmooth) (P : PeriodicOrbit E Q) :
    AsymMap₂ Φ δm δp φ P (φ.twist hU) P :=
  let u := trivCyl₂ hΦ hm hp φ P
  AsymMap₂.ofEnds u.a u.v u.smooth_a u.smooth_v u.per_a u.per_v 0 0 0 0 u.dec_ap u.dec_am (u.dec_vp.congr rfl (by rw [φ.twist_loop hU]; rfl)) u.dec_vm

/-- The trivialization by `φ`; at the positive end it differs from that of `φ^U` by `U(kt)⁻¹`. -/
def twTriv (hΦ : IsProperEmbedding E Φ) (hm : ∀ m, 0 < δm m) (hp : ∀ m, 0 < δp m) (hP : IsReebOrbit H P) (hφ : φ.IsFor P) :
    (twCyl hΦ hm hp φ hU P).Triv :=
  let 𝓉 := trivTriv hΦ (fun m => lt_min (hm m) (hp m)) hP hφ
  { e := 𝓉.e
    mem := 𝓉.mem
    inj := 𝓉.inj
    surj := 𝓉.surj
    complex := 𝓉.complex
    per := 𝓉.per
    βm := UnitaryLoop.one _
    βp := (U.cover P.k).inv
    smooth_m := UnitaryLoop.isSmooth_one
    smooth_p := (hU.cover P.k).inv
    lim_m := 𝓉.lim_m
    lim_p := 𝓉.lim_p.congr rfl (funext fun t => ContinuousLinearMap.ext fun w => by
      have h1 : (U.cover P.k).U (t : S¹) = U.U ((P.k * t + 0 : ℝ) : S¹) := by
        change U.U (P.k • (t : S¹)) = _
        rw [← AddCircle.coe_nsmul, nsmul_eq_mul, add_zero]
      have h2 := φ.twist_D hU (P.k * t + 0) ((U.cover P.k).inv.U (t : S¹) w)
      rw [← h1, (U.cover P.k).apply_inv] at h2
      have h3 : (φ.twist hU).loop ((P.k * t + 0 : ℝ) : S¹) = φ.loop ((P.k * t + 0 : ℝ) : S¹) := congrFun (φ.twist_loop hU) _
      change tanMap E Φ ((φ.twist hU).loop ((P.k * t + 0 : ℝ) : S¹)) ((φ.twist hU).D (P.k * t + 0, 0) (0, (U.cover P.k).inv.U (t : S¹) w)) =
        tanMap E Φ (φ.loop ((P.k * t + 0 : ℝ) : S¹)) (φ.D (P.k * t + 0, 0) (0, w))
      rw [h2, h3]) }

theorem maslov_inv_loop (V : UnitaryLoop (stdCS (n - 1))) : maslov (spLoop V.inv) = -maslov (spLoop V) := by
  have h : spLoop V.inv = (spLoop V)⁻¹ := eq_inv_of_mul_eq_one_left (ContinuousMap.ext fun t => Subtype.ext (ContinuousLinearMap.ext fun v => V.inv_apply t v))
  rw [h, maslov_inv]

/-- **The relative Chern number of the trivial cylinder with the coordinates `φ` and `φ^U` is `k μ_M(U)`.** -/
theorem twCyl_chern (𝒜 : Ambient J Φ) (hP : IsReebOrbit H P) (hφ : φ.IsFor P) (hm : StrictMono δm) (hp : StrictMono δp) (hm2 : ∀ m, δm m < 2 * Real.pi)
    (am : ∀ m, IsAdmissibleWeight J P (δm m)) (ap : ∀ m, IsAdmissibleWeight J P (δp m)) :
    (twCyl 𝒜.emb (fun m => (am m).1) (fun m => (ap m).1) φ hU P).chern = P.k * maslov (spLoop U) := by
  have h0 : ∀ m, 0 < min (δm m) (δp m) := fun m => lt_min (am m).1 (ap m).1
  have h1 := AsymMap.chern_eq 𝒜 hP hP hφ (hφ.twist hU) (strictMono_min hm hp) (fun m => (min_le_left _ _).trans_lt (hm2 m)) (fun m => (am m).mono (h0 m) (min_le_left _ _))
      (fun m => (ap m).mono (h0 m) (min_le_right _ _)) (twTriv hU 𝒜.emb (fun m => (am m).1) (fun m => (ap m).1) hP hφ)
  refine h1.trans ?_
  change maslov (spLoop (UnitaryLoop.one _)) - maslov (spLoop (U.cover P.k).inv) = _
  have h2 : spLoop (U.cover P.k) = coverSp P.k (spLoop U) := rfl
  rw [UnitaryLoop.maslov_one, maslov_inv_loop, h2, maslov_cover]; ring

/-- The loop `e^{2πilt}`. -/
def powU (J₀ : ComplexStr (GWMemoir.StdE (n - 1))) (l : ℤ) : UnitaryLoop J₀ where
  U := ⟨fun t => (rotLoopPow J₀ l t : GWMemoir.StdE (n - 1) →L[ℝ] GWMemoir.StdE (n - 1)), continuous_subtype_val.comp (rotLoopPow J₀ l).continuous⟩
  complex x v := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    change (rotLoopPow J₀ l (t : S¹) : GWMemoir.StdE (n - 1) →L[ℝ] GWMemoir.StdE (n - 1)) (J₀.J v) = J₀.J ((rotLoopPow J₀ l (t : S¹) : GWMemoir.StdE (n - 1) →L[ℝ] GWMemoir.StdE (n - 1)) v)
    rw [rotLoopPow_coe]
    change Real.cos _ • J₀.J v + Real.sin _ • J₀.J (J₀.J v) = J₀.J (Real.cos _ • v + Real.sin _ • J₀.J v)
    rw [map_add, map_smul, map_smul]
  isom x u v := by
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
    change ⟪(rotLoopPow J₀ l (t : S¹) : GWMemoir.StdE (n - 1) →L[ℝ] GWMemoir.StdE (n - 1)) u, (rotLoopPow J₀ l (t : S¹) : GWMemoir.StdE (n - 1) →L[ℝ] GWMemoir.StdE (n - 1)) v⟫ = _
    rw [rotLoopPow_coe]
    change ⟪Real.cos _ • u + Real.sin _ • J₀.J u, Real.cos _ • v + Real.sin _ • J₀.J v⟫ = _
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, J₀.isom, J₀.skew]
    have := Real.sin_sq_add_cos_sq (2 * Real.pi * (l * t))
    linear_combination ⟪u, v⟫ * this

theorem isSmooth_powU (J₀ : ComplexStr (GWMemoir.StdE (n - 1))) (l : ℤ) : (powU J₀ l).IsSmooth := by
  have h : (fun t : ℝ => (powU J₀ l).U (t : S¹)) = fun t : ℝ => Real.cos (2 * Real.pi * (l * t)) • ContinuousLinearMap.id ℝ _ + Real.sin (2 * Real.pi * (l * t)) • J₀.J :=
    funext fun t => by
      change (rotLoopPow J₀ l (t : S¹) : GWMemoir.StdE (n - 1) →L[ℝ] GWMemoir.StdE (n - 1)) = _
      rw [rotLoopPow_coe]; rfl
  rw [UnitaryLoop.IsSmooth, h]
  exact ((Real.contDiff_cos.comp (by fun_prop)).smul contDiff_const).add ((Real.contDiff_sin.comp (by fun_prop)).smul contDiff_const)

/-- **For every periodic orbit and every `l ∈ ℤ` there are special coordinates `φ_±` for which the trivial cylinder has the relative Chern number `l k (n - 1)`.** -/
theorem exists_chern (𝒜 : Ambient J Φ) (P : orbits H) (d : WeightSequence J) (l : ℤ) :
    ∃ (φm φp : StdCoord J) (_ : φm.IsFor P.1) (_ : φp.IsFor P.1) (u : AsymMap₂ Φ (fun m => (d.δ m).δ (some P)) (fun m => (d.δ m).δ (some P)) φm P.1 φp P.1),
      (∀ x, u.a x = P.1.T * x.1 ∧ u.v x = φm.loop ((P.1.k * x.2 : ℝ) : S¹)) ∧ u.chern = P.1.k * (l * (n - 1 : ℕ)) := by
  obtain ⟨γ, hγ⟩ := P.1.reps_nonempty
  obtain ⟨φ, hφ'⟩ := lemma_18_13_std (J := J) P.2 γ hγ
  have hφ : φ.IsFor P.1 := ⟨γ, hγ, hφ'⟩
  have ad : ∀ m, IsAdmissibleWeight J P.1 ((d.δ m).δ (some P)) := fun m => (d.δ m).admissible P
  have hU := isSmooth_powU (stdCS (n - 1)) l
  refine ⟨φ, φ.twist hU, hφ, hφ.twist hU, twCyl 𝒜.emb (fun m => (ad m).1) (fun m => (ad m).1) φ hU P.1, fun x => ⟨rfl, ?_⟩, ?_⟩
  · change φ.loop ((P.1.k * x.2 + 0 : ℝ) : S¹) = _; rw [add_zero]
  · rw [twCyl_chern hU 𝒜 P.2 hφ (d.strictMono _) (d.strictMono _) (fun m => (d.δ m).lt _) ad ad]
    have h : spLoop (powU (stdCS (n - 1)) l) = rotLoopPow (stdCS (n - 1)) l := ContinuousMap.ext fun t => Subtype.ext rfl
    rw [h, maslov_rotLoopPow, cdim_stdCS]

/-- **On the ellipsoids `E(1, b)`**, `b ≥ 1` irrational, every integer is the relative Chern number of a trivial cylinder over a simple periodic orbit. -/
theorem ellipsoid_chern {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (N : ℕ) (Φ : S3 → Fin N → ℝ) (d : WeightSequence (ellCJ hb)) (_ : Ambient (ellCJ hb) Φ) (P : orbits (ellSH hb)), ∀ l : ℤ,
      ∃ (φm φp : StdCoord (ellCJ hb)) (_ : φm.IsFor P.1) (_ : φp.IsFor P.1)
        (u : AsymMap₂ Φ (fun m => (d.δ m).δ (some P)) (fun m => (d.δ m).δ (some P)) φm P.1 φp P.1), u.chern = l := by
  obtain ⟨N, e, h1, h2, h3⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, R3)) (M := S3)
  have hΦ := (IsProperEmbedding.of_compactSpace h1 h2.injective h3).linearEquiv_comp (EuclideanSpace.equiv (Fin N) ℝ)
  obtain ⟨d⟩ := exists_weightSequence (ellCJ hb) (Ellipsoid.isNondegenerate_ell hb hirr)
  obtain ⟨𝒜⟩ := exists_ambient (ellCJ hb) hΦ
  let P : orbits (ellSH hb) := ⟨_, Ellipsoid.isReebOrbit_circle hb 1 le_rfl⟩
  refine ⟨N, _, d, 𝒜, P, fun l => ?_⟩
  obtain ⟨φm, φp, a1, a2, u, -, hu⟩ := exists_chern 𝒜 P d l
  refine ⟨φm, φp, a1, a2, u, hu.trans ?_⟩
  have h4 : P.1.k = 1 := rfl
  rw [h4]; norm_num

end Fredholm

end SFT
