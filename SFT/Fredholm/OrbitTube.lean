import SFT.Fredholm.FrozenNeck
import SFT.Orbit.OrbitExample

/-!
# A tube of a periodic orbit in `ℝ^{2n-1}`

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §11, §18.3, Definition 18.12 and Lemma 18.13.

* `stdTube σ i₀ : S¹ × ℝ^K → ℝ^ι`, `(t, v) ↦ ((2 + v_{i₀}) e^{2πit}, (v_i)_{i ≠ i₀})`, `σ : Option K ≃ ι`: for `v_{i₀} > -2` a diffeomorphism onto the
  complement of a linear subspace of codimension `2`; `stdTubeHomeo` is this map as an open partial homeomorphism.
* `contDiffAt_push`, `exists_extends`: extension of `J̃` from the image of an open embedding, by a cut-off.
* **`exists_orbitTube`**: let `H` be a stable Hamiltonian structure on `Q`, `dim Q = 2n - 1 ≥ 3`, `Q` Hausdorff, not necessarily compact, `J` compatible, and `γ`
  a representative of a periodic orbit.  If `card ι = dim Q`, there are a diffeomorphism `Φ` from an open neighbourhood `U` of `γ(S¹)` onto an open subset of
  `ℝ^ι` and a smooth family `𝐉` of endomorphisms of `ℝ × ℝ^ι`, defined on all of `ℝ^ι`, which extends `J̃|_U`.
* `not_nonempty_orbitChart`: for `dim Q = 1` there is no such map, because a circle has no immersion in `ℝ¹`.

The tube is the special coordinate transformation of Lemma 18.13, followed by `stdTube`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped Manifold RealInnerProductSpace ContDiff
open SFT.Orbit

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

/-! ## 1. The standard tube -/

section Ring

variable {K ι : Type} [Fintype K] [DecidableEq K] [Fintype ι] (σ : Option K ≃ ι) (i₀ : K)

/-- `(z, v) ↦ (z, (v_i)_{i ≠ i₀})`: the coordinate `none` is `Re z`, the coordinate `i₀` is `Im z`. -/
def stdTubeLin : ℂ × EuclideanSpace ℝ K →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi fun j =>
  match σ.symm j with
  | none => Complex.reCLM.comp (ContinuousLinearMap.fst ℝ _ _)
  | some i => if i = i₀ then Complex.imCLM.comp (ContinuousLinearMap.fst ℝ _ _)
      else (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ _ _)

theorem stdTubeLin_none (x : ℂ × EuclideanSpace ℝ K) : stdTubeLin σ i₀ x (σ none) = x.1.re := by
  simp only [stdTubeLin, ContinuousLinearMap.coe_pi', σ.symm_apply_apply]; rfl

theorem stdTubeLin_self (x : ℂ × EuclideanSpace ℝ K) : stdTubeLin σ i₀ x (σ (some i₀)) = x.1.im := by
  simp only [stdTubeLin, ContinuousLinearMap.coe_pi', σ.symm_apply_apply, if_pos]; rfl

theorem stdTubeLin_some (x : ℂ × EuclideanSpace ℝ K) {i : K} (h : i ≠ i₀) : stdTubeLin σ i₀ x (σ (some i)) = x.2 i := by
  simp only [stdTubeLin, ContinuousLinearMap.coe_pi', σ.symm_apply_apply, if_neg h]; rfl

/-- The coordinate `z`. -/
def stdTubeZ (x : ι → ℝ) : ℂ := ⟨x (σ none), x (σ (some i₀))⟩

theorem continuous_stdTubeZ : Continuous (stdTubeZ σ i₀) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun x : ι → ℝ => (x (σ none), x (σ (some i₀)))) ((continuous_apply _).prodMk (continuous_apply _))

/-- **`(t, v) ↦ ((2 + v_{i₀}) e^{2πit}, (v_i)_{i ≠ i₀})`.** -/
def stdTube (y : S¹ × EuclideanSpace ℝ K) : ι → ℝ := stdTubeLin σ i₀ (((2 + y.2 i₀ : ℝ) : ℂ) * unitLoop y.1, y.2)

theorem stdTubeZ_stdTube (y : S¹ × EuclideanSpace ℝ K) : stdTubeZ σ i₀ (stdTube σ i₀ y) = ((2 + y.2 i₀ : ℝ) : ℂ) * unitLoop y.1 :=
  Complex.ext (stdTubeLin_none σ i₀ _) (stdTubeLin_self σ i₀ _)

/-- The inverse of `stdTube`. -/
def stdTubeInv (x : ι → ℝ) : S¹ × EuclideanSpace ℝ K :=
  (planeAngle (stdTubeZ σ i₀ x), WithLp.toLp 2 fun i => if i = i₀ then ‖stdTubeZ σ i₀ x‖ - 2 else x (σ (some i)))

theorem norm_unitLoop (t : S¹) : ‖unitLoop t‖ = 1 := by
  obtain ⟨t, rfl⟩ := surjective_coeCircle t
  rw [unitLoop_coe, show 2 * (Real.pi : ℂ) * t * Complex.I = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem unitLoop_planeAngle (z : ℂ) : (‖z‖ : ℂ) * unitLoop (planeAngle z) = z := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [planeAngle, unitLoop_coe]
  have h : 2 * (Real.pi : ℂ) * ((Complex.arg z / (2 * Real.pi) : ℝ) : ℂ) * Complex.I = Complex.arg z * Complex.I := by
    push_cast; field_simp
  rw [h]; exact Complex.norm_mul_exp_arg_mul_I z

theorem planeAngle_mul {r : ℝ} (hr : 0 < r) (t : S¹) : planeAngle ((r : ℂ) * unitLoop t) = t := by
  rw [planeAngle, Complex.arg_real_mul _ hr]; exact planeAngle_unitLoop t

variable {σ i₀}

theorem norm_stdTubeZ_stdTube {y : S¹ × EuclideanSpace ℝ K} (hy : -2 < y.2 i₀) : ‖stdTubeZ σ i₀ (stdTube σ i₀ y)‖ = 2 + y.2 i₀ := by
  rw [stdTubeZ_stdTube, norm_mul, norm_unitLoop, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]

theorem stdTubeInv_stdTube {y : S¹ × EuclideanSpace ℝ K} (hy : -2 < y.2 i₀) : stdTubeInv σ i₀ (stdTube σ i₀ y) = y := by
  refine Prod.ext ?_ (PiLp.ext fun i => ?_)
  · change planeAngle (stdTubeZ σ i₀ (stdTube σ i₀ y)) = y.1
    rw [stdTubeZ_stdTube]; exact planeAngle_mul (by linarith) _
  · change (if i = i₀ then ‖stdTubeZ σ i₀ (stdTube σ i₀ y)‖ - 2 else stdTube σ i₀ y (σ (some i))) = y.2 i
    split_ifs with h
    · rw [norm_stdTubeZ_stdTube hy, h]; ring
    · exact stdTubeLin_some σ i₀ _ h

theorem stdTube_stdTubeInv (x : ι → ℝ) : stdTube σ i₀ (stdTubeInv σ i₀ x) = x := by
  have h1 : (stdTubeInv σ i₀ x).2 i₀ = ‖stdTubeZ σ i₀ x‖ - 2 := if_pos rfl
  have h2 : ((2 + (stdTubeInv σ i₀ x).2 i₀ : ℝ) : ℂ) * unitLoop (stdTubeInv σ i₀ x).1 = stdTubeZ σ i₀ x := by
    rw [h1, add_sub_cancel]; exact unitLoop_planeAngle _
  funext j
  obtain ⟨o, rfl⟩ := σ.surjective j
  rw [stdTube, h2]
  rcases o with _ | i
  · exact stdTubeLin_none σ i₀ _
  · by_cases h : i = i₀
    · rw [h]; exact stdTubeLin_self σ i₀ _
    · rw [stdTubeLin_some σ i₀ _ h]; exact if_neg h

variable (σ i₀)

theorem continuous_stdTube : Continuous (stdTube σ i₀) := by unfold stdTube; fun_prop

theorem continuousOn_stdTubeInv : ContinuousOn (stdTubeInv σ i₀) {x | stdTubeZ σ i₀ x ≠ 0} := by
  refine ContinuousOn.prodMk (contMDiffOn_planeAngle.continuousOn.comp (continuous_stdTubeZ σ i₀).continuousOn fun x hx => hx) ?_
  refine ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).continuousOn
  split_ifs
  · exact (continuous_stdTubeZ σ i₀).norm.sub continuous_const
  · exact continuous_apply _

/-- `stdTube` as an open partial homeomorphism. -/
def stdTubeHomeo : OpenPartialHomeomorph (S¹ × EuclideanSpace ℝ K) (ι → ℝ) where
  toFun := stdTube σ i₀
  invFun := stdTubeInv σ i₀
  source := {y | -2 < y.2 i₀}
  target := {x | stdTubeZ σ i₀ x ≠ 0}
  map_source' y hy := norm_ne_zero_iff.1 (by rw [norm_stdTubeZ_stdTube hy]; have : -2 < y.2 i₀ := hy; linarith)
  map_target' x hx := by
    change -2 < (stdTubeInv σ i₀ x).2 i₀
    rw [show (stdTubeInv σ i₀ x).2 i₀ = ‖stdTubeZ σ i₀ x‖ - 2 from if_pos rfl]
    have := norm_pos_iff.2 hx; linarith
  left_inv' _ hy := stdTubeInv_stdTube hy
  right_inv' x _ := stdTube_stdTubeInv x
  open_source := isOpen_lt continuous_const (by fun_prop)
  open_target := isOpen_ne_fun (continuous_stdTubeZ σ i₀) continuous_const
  continuousOn_toFun := (continuous_stdTube σ i₀).continuousOn
  continuousOn_invFun := continuousOn_stdTubeInv σ i₀

/-- `stdTube` on `ℝ × ℝ^K`. -/
def stdTubeLift (y : ℝ × EuclideanSpace ℝ K) : ι → ℝ := stdTube σ i₀ (covMap y)

theorem stdTubeLift_eq : stdTubeLift σ i₀ = fun y : ℝ × EuclideanSpace ℝ K =>
    stdTubeLin σ i₀ (((2 + y.2 i₀ : ℝ) : ℂ) * Complex.exp (2 * Real.pi * y.1 * Complex.I), y.2) := funext fun y => by
  rw [stdTubeLift, stdTube, covMap, unitLoop_coe]

theorem contDiff_stdTubeLift : ContDiff ℝ ∞ (stdTubeLift σ i₀) := by
  rw [stdTubeLift_eq]
  have h0 : ContDiff ℝ ∞ fun y : ℝ × EuclideanSpace ℝ K => 2 + y.2 i₀ :=
    contDiff_const.add ((EuclideanSpace.proj i₀ : EuclideanSpace ℝ K →L[ℝ] ℝ).contDiff.comp contDiff_snd)
  have h1 : ContDiff ℝ ∞ fun y : ℝ × EuclideanSpace ℝ K => (y.1 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  exact (stdTubeLin σ i₀).contDiff.comp (((Complex.ofRealCLM.contDiff.comp h0).mul
    (((contDiff_const.mul h1).mul contDiff_const).cexp)).prodMk contDiff_snd)

variable {σ i₀} in
/-- The tangent maps are bijective. -/
theorem bijective_stdTubeLift {y : ℝ × EuclideanSpace ℝ K} (hy : -2 < y.2 i₀) : Bijective (fderiv ℝ (stdTubeLift σ i₀) y) := by
  set e := Complex.exp (2 * Real.pi * y.1 * Complex.I) with he
  have h0 : HasFDerivAt (fun y : ℝ × EuclideanSpace ℝ K => ((2 + y.2 i₀ : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((EuclideanSpace.proj i₀ : EuclideanSpace ℝ K →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ _))) y :=
    Complex.ofRealCLM.hasFDerivAt.comp y
      (((EuclideanSpace.proj i₀ : EuclideanSpace ℝ K →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ _)).hasFDerivAt.const_add 2)
  have h1 : HasFDerivAt (fun y : ℝ × EuclideanSpace ℝ K => Complex.exp (2 * Real.pi * y.1 * Complex.I)) _ y :=
    ((((Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ K))).hasFDerivAt (x := y)).const_mul (2 * Real.pi : ℂ)).mul_const Complex.I).cexp
  have h2 := (stdTubeLin σ i₀).hasFDerivAt.comp y ((h0.mul h1).prodMk hasFDerivAt_snd)
  change HasFDerivAt (fun y : ℝ × EuclideanSpace ℝ K =>
    stdTubeLin σ i₀ (((2 + y.2 i₀ : ℝ) : ℂ) * Complex.exp (2 * Real.pi * y.1 * Complex.I), y.2)) _ y at h2
  rw [← stdTubeLift_eq] at h2
  have h3 : ∀ v : ℝ × EuclideanSpace ℝ K, fderiv ℝ (stdTubeLift σ i₀) y v =
      stdTubeLin σ i₀ (e * ((v.2 i₀ : ℂ) + ((2 + y.2 i₀) * (2 * Real.pi) * v.1 : ℝ) * Complex.I), v.2) := fun v => by
    rw [h2.fderiv]
    refine congrArg (stdTubeLin σ i₀) (Prod.ext ?_ rfl)
    change ((2 + y.2 i₀ : ℝ) : ℂ) * (e * (Complex.I * ((2 * Real.pi : ℂ) * (v.1 : ℂ)))) + e * (v.2 i₀ : ℂ) =
      e * ((v.2 i₀ : ℂ) + ((2 + y.2 i₀) * (2 * Real.pi) * v.1 : ℝ) * Complex.I)
    push_cast; ring
  have hr : 0 < 2 + y.2 i₀ := by linarith
  have hinj : Injective (fderiv ℝ (stdTubeLift σ i₀) y).toLinearMap := (injective_iff_map_eq_zero _).2 fun v hv => by
    have hv' : stdTubeLin σ i₀ (e * ((v.2 i₀ : ℂ) + ((2 + y.2 i₀) * (2 * Real.pi) * v.1 : ℝ) * Complex.I), v.2) = 0 := (h3 v).symm.trans hv
    have a1 : e * ((v.2 i₀ : ℂ) + ((2 + y.2 i₀) * (2 * Real.pi) * v.1 : ℝ) * Complex.I) = 0 :=
      Complex.ext ((stdTubeLin_none σ i₀ _).symm.trans (congrFun hv' _)) ((stdTubeLin_self σ i₀ _).symm.trans (congrFun hv' _))
    have a2 := (mul_eq_zero.1 a1).resolve_left (Complex.exp_ne_zero _)
    have a3 : v.2 i₀ = 0 := by simpa using congrArg Complex.re a2
    have a4 : (2 + y.2 i₀) * (2 * Real.pi) * v.1 = 0 := by simpa using congrArg Complex.im a2
    have a5 : v.1 = 0 := (mul_eq_zero.1 a4).resolve_left (by positivity)
    refine Prod.ext a5 (PiLp.ext fun i => ?_)
    by_cases h : i = i₀
    · rw [h]; exact a3
    · exact (stdTubeLin_some σ i₀ (_, v.2) h).symm.trans (congrFun hv' _)
  refine ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 hinj⟩
  rw [finrank_prod, finrank_self, finrank_euclideanSpace, finrank_fintype_fun_eq_card, ← Fintype.card_congr σ, Fintype.card_option, add_comm]

end Ring

/-! ## 2. Smooth local sections -/

section Section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- A smooth map with bijective tangent map at `y` has a smooth inverse near `Ψ(y)`. -/
theorem exists_smooth_section {Ψ : ℝ × F → Q} {y : ℝ × F} (h : ContMDiffAt 𝓘(ℝ, ℝ × F) 𝓘(ℝ, E) ∞ Ψ y) (hb : Bijective (mapD E Ψ y)) :
    ∃ s : Q → ℝ × F, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × F) ∞ s (Ψ y) ∧ s (Ψ y) = y ∧ ∀ᶠ q in 𝓝 (Ψ y), Ψ (s q) = q := by
  have : CompleteSpace (ℝ × F) := FiniteDimensional.complete ℝ _
  obtain ⟨e, h1, h2⟩ := exists_chart_equiv h hb
  let g := h1.localInverse _ _ _
  have g1 : ContDiffAt ℝ ∞ g (extChartAt 𝓘(ℝ, E) (Ψ y) (Ψ y)) := h2.to_localInverse h1.hasFDerivAt (by simp)
  have g2 : g (extChartAt 𝓘(ℝ, E) (Ψ y) (Ψ y)) = y := h1.localInverse_apply_image
  have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (extChartAt 𝓘(ℝ, E) (Ψ y)) (Ψ y) := contMDiffAt_extChartAt
  have hs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × F) ∞ (g ∘ extChartAt 𝓘(ℝ, E) (Ψ y)) (Ψ y) := g1.contMDiffAt.comp _ hc
  refine ⟨g ∘ extChartAt 𝓘(ℝ, E) (Ψ y), hs, g2, ?_⟩
  have h3 := hc.continuousAt.eventually h1.eventually_right_inverse
  have h4 : ContinuousAt (fun q => Ψ ((g ∘ extChartAt 𝓘(ℝ, E) (Ψ y)) q)) (Ψ y) := by
    refine ContinuousAt.comp (g := Ψ) ?_ hs.continuousAt
    rw [show (g ∘ extChartAt 𝓘(ℝ, E) (Ψ y)) (Ψ y) = y from g2]; exact h.continuousAt
  have h5 : ∀ᶠ q in 𝓝 (Ψ y), Ψ ((g ∘ extChartAt 𝓘(ℝ, E) (Ψ y)) q) ∈ (chartAt E (Ψ y)).source := by
    refine h4.eventually ((chartAt E (Ψ y)).open_source.mem_nhds ?_)
    simp only
    rw [show (g ∘ extChartAt 𝓘(ℝ, E) (Ψ y)) (Ψ y) = y from g2]; exact mem_chart_source E _
  filter_upwards [h3, h5, (chartAt E (Ψ y)).open_source.mem_nhds (mem_chart_source E (Ψ y))] with q a1 a2 a3
  exact (symm_extChartAt a2).symm.trans ((congrArg (extChartAt 𝓘(ℝ, E) (Ψ y)).symm a1).trans (symm_extChartAt a3))

end Section

/-! ## 3. Extension of a field from an open set -/

section Push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The field `(id × DΦ) A(S(x)) (id × DS)` is smooth, for smooth maps `S : O → U ⊂ Q`, `Φ : U → V` and a smooth field `A` on `Q`. -/
theorem contDiffOn_push {A : Q → ℝ × E →L[ℝ] ℝ × E} (hA : IsSmoothCyl A) {O : Set V} (hO : IsOpen O) {U : Set Q} (hU : IsOpen U) {S : V → Q} {Φ : Q → V}
    (hS : ContMDiffOn 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ S O) (hΦ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ U) (hSU : MapsTo S O U) :
    ContDiffOn ℝ ∞ (fun x => (idProd (A := E) (B := V) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) Φ (S x))).comp ((A (S x)).comp
      (idProd (A := V) (B := E) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) S x)))) O := fun x₀ hx₀ => by
  refine ContDiffAt.contDiffWithinAt ?_
  set q := S x₀ with hq
  set ψ := extChartAt 𝓘(ℝ, E) q
  have hSc : ∀ x ∈ O, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ S x := fun x hx => hS.contMDiffAt (hO.mem_nhds hx)
  have hΦc : ∀ p ∈ U, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ p := fun p hp => hΦ.contMDiffAt (hU.mem_nhds hp)
  have hψ : ∀ p ∈ (chartAt E q).source, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ p (coframeAt (E := E) q p) := fun p hp => by
    rw [← mfderiv_extChartAt_eq hp]
    exact (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) hp |>.mdifferentiableAt (by simp)).hasMFDerivAt
  -- `Φ ∘ ψ⁻¹`
  have b1 : ∀ p ∈ (chartAt E q).source, p ∈ U → ContDiffAt ℝ ∞ (Φ ∘ ψ.symm) (ψ p) := fun p hp hpU => by
    have c1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ.symm ψ.target := contMDiffOn_extChartAt_symm q
    have c2 := c1.contMDiffAt ((isOpen_extChartAt_target q).mem_nhds (extChartAt_mem_target hp))
    have c3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ Φ (ψ.symm (ψ p)) := by rw [show ψ.symm (ψ p) = p from symm_extChartAt hp]; exact hΦc p hpU
    exact (c3.comp _ c2).contDiffAt
  have b2 : ∀ p ∈ (chartAt E q).source, p ∈ U →
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) Φ p : E →L[ℝ] V) = (fderiv ℝ (Φ ∘ ψ.symm) (ψ p)).comp (coframeAt q p) := fun p hp hpU => by
    have c1 := ((b1 p hp hpU).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.comp p (hψ p hp)
    have c2 : (Φ ∘ ψ.symm) ∘ ψ =ᶠ[𝓝 p] Φ := by
      filter_upwards [(chartAt E q).open_source.mem_nhds hp] with x hx
      exact congrArg Φ (symm_extChartAt hx)
    exact hasMFDerivAt_unique ((hΦc p hpU).mdifferentiableAt (by simp)).hasMFDerivAt (c1.congr_of_eventuallyEq c2.symm)
  -- `ψ ∘ S`
  have b3 : ContDiffAt ℝ ∞ (ψ ∘ S) x₀ := by
    have c1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ (S x₀) := contMDiffAt_extChartAt
    exact (c1.comp _ (hSc x₀ hx₀)).contDiffAt
  have b4 : ∀ x ∈ O, S x ∈ (chartAt E q).source →
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) S x : V →L[ℝ] E) = (frameAt q (S x)).comp (fderiv ℝ (ψ ∘ S) x) := fun x hx hp => by
    obtain ⟨D, hD⟩ : ∃ D : V →L[ℝ] E, D = mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) S x := ⟨_, rfl⟩
    have c0 := ((hSc x hx).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [← hD] at c0 ⊢
    have c2 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ ∘ S) x ((coframeAt (E := E) q (S x)).comp D : V →L[ℝ] E) := (hψ (S x) hp).comp x c0
    have c1 : fderiv ℝ (ψ ∘ S) x = (coframeAt (E := E) q (S x)).comp D := HasFDerivAt.fderiv (𝕜 := ℝ) (E := V) (F := E) c2.hasFDerivAt
    rw [c1]
    refine ContinuousLinearMap.ext fun v => ?_
    exact (frameAt_coframeAt hp _).symm
  have hs : ∀ᶠ x in 𝓝 x₀, S x ∈ (chartAt E q).source :=
    (hSc x₀ hx₀).continuousAt.eventually ((chartAt E q).open_source.mem_nhds (mem_chart_source E q))
  have b5 : (fun x => (idProd (A := E) (B := V) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) Φ (S x))).comp ((A (S x)).comp
      (idProd (A := V) (B := E) (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) S x)))) =ᶠ[𝓝 x₀] fun x => (idProd (fderiv ℝ (Φ ∘ ψ.symm) (ψ (S x)))).comp
        ((cylChart A q (ψ (S x))).comp (idProd (fderiv ℝ (ψ ∘ S) x))) := by
    filter_upwards [hs, hO.mem_nhds hx₀] with x hx hxO
    simp only [cylChart]
    rw [b2 _ hx (hSU hxO), b4 x hxO hx, idProd_comp, idProd_comp, show ψ.symm (ψ (S x)) = S x from symm_extChartAt hx]
    rfl
  refine ContDiffAt.congr_of_eventuallyEq ?_ b5
  have d1 : ContDiffAt ℝ ∞ (fun y => (idProd (fderiv ℝ (Φ ∘ ψ.symm) y)).comp (cylChart A q y)) (ψ q) :=
    (contDiffAt_idProd ((b1 q (mem_chart_source E q) (hSU hx₀)).fderiv_right (m := ∞) le_rfl)).clm_comp
      ((hA q).contDiffAt ((isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q)))
  have d2 : ContDiffAt ℝ ∞ (fun x => idProd (fderiv ℝ (ψ ∘ S) x)) x₀ := contDiffAt_idProd (b3.fderiv_right (m := ∞) le_rfl)
  exact (ContDiffAt.comp x₀ (g := fun y => (idProd (fderiv ℝ (Φ ∘ ψ.symm) y)).comp (cylChart A q y)) d1 b3).clm_comp d2

end Push

/-! ## 4. The tube of an orbit -/

section Tube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {ι : Type} [Fintype ι]

/-- **From an open embedding to the data**: let `e` be a diffeomorphism from an open set containing `γ(S¹)` onto an open subset of `ℝ^ι`.  After making the
open set smaller, `J̃` has a smooth extension to all of `ℝ^ι`. -/
theorem exists_extends (J : H.CompatibleJ) {γ : S¹ → Q} (hγ : Continuous γ) (e : OpenPartialHomeomorph Q (ι → ℝ)) (hm : ∀ t, γ t ∈ e.source)
    (h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) ∞ e e.source) (h2 : ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ∞ e.symm e.target) :
    ∃ (c : OrbitChart E γ ι) (e' : OpenPartialHomeomorph Q (ι → ℝ)) (A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι),
      e'.source = c.U ∧ ⇑e' = c.Φ ∧ ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ∞ e'.symm e'.target ∧ ContDiff ℝ ∞ A ∧ c.Extends J A := by
  have h3 : ∀ q ∈ e.source, ∀ v : E, (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) e.symm (e q) : (ι → ℝ) →L[ℝ] E)
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) e q : E →L[ℝ] (ι → ℝ)) v) = v := fun q hq v => by
    have a1 := ((h2.contMDiffAt (e.open_target.mem_nhds (e.map_source hq))).mdifferentiableAt (by simp)).hasMFDerivAt
    have a2 := ((h1.contMDiffAt (e.open_source.mem_nhds hq)).mdifferentiableAt (by simp)).hasMFDerivAt
    have a3 : e.symm ∘ e =ᶠ[𝓝 q] id := by
      filter_upwards [e.open_source.mem_nhds hq] with x hx using e.left_inv hx
    have a4 := hasMFDerivAt_unique ((a1.comp q a2).congr_of_eventuallyEq a3.symm) (hasMFDerivAt_id q)
    exact congrArg (fun L : E →L[ℝ] E => L v) a4
  have hK : IsClosed (range fun t => e (γ t)) :=
    (isCompact_range (e.continuousOn.comp_continuous hγ hm)).isClosed
  obtain ⟨χ, O₁, a1, a2, a3, -, a5, a6, -⟩ := exists_contDiff_cutoff hK e.open_target (range_subset_iff.2 fun t => e.map_source (hm t))
  have hU : IsOpen (e.source ∩ e ⁻¹' O₁) := e.isOpen_inter_preimage a2
  refine ⟨⟨e, e.source ∩ e ⁻¹' O₁, hU, fun t => ⟨hm t, a3 (mem_range_self t)⟩, h1.mono inter_subset_left, fun t v w hvw => ?_⟩,
    e.restr (e.source ∩ e ⁻¹' O₁), fun x => χ x • ((idProd (A := E) (B := ι → ℝ) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) e (e.symm x))).comp
      ((J.Jtilde (e.symm x)).comp (idProd (A := ι → ℝ) (B := E) (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) e.symm x)))), ?_, rfl, ?_, ?_, fun q hq a v => ?_⟩
  · have b1 := congrArg (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) e.symm (e (γ t)) : (ι → ℝ) →L[ℝ] E) hvw
    exact (h3 _ (hm t) v).symm.trans (b1.trans (h3 _ (hm t) w))
  · rw [e.restr_source, hU.interior_eq]; exact inter_eq_right.2 inter_subset_left
  · exact h2.mono fun x hx => hx.1
  · exact contDiff_cutoff_smul a1 e.open_target a6 (contDiffOn_push J.toCylJ.smooth e.open_target e.open_source h2 h1 e.symm.mapsTo)
  · have b1 : χ (e q) = 1 := a5 _ hq.2
    have b2 : e.symm (e q) = q := e.left_inv hq.1
    have b3 : idProd (A := ι → ℝ) (B := E) (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) e.symm (e q))
        (a, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) e q : E →L[ℝ] (ι → ℝ)) v) = (a, v) :=
      (idProd_apply _ _).trans (Prod.ext rfl (h3 q hq.1 v))
    have key : ∀ q', q' = q → (χ (e q) • ((idProd (A := E) (B := ι → ℝ) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) e q')).comp
        ((J.Jtilde q').comp (idProd (A := ι → ℝ) (B := E) (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) e.symm (e q))))))
          (a, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) e q : E →L[ℝ] (ι → ℝ)) v) =
        ((J.Jtilde q (a, v)).1, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) e q : E →L[ℝ] (ι → ℝ)) (J.Jtilde q (a, v)).2) := fun q' hq' => by
      subst hq'
      rw [b1, one_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, b3]
      exact idProd_apply _ _
    exact key _ b2

/-- **The tube of a periodic orbit**: let `dim Q = 2n - 1`, `n ≥ 2`, and `card ι = dim Q`.  For every representative `γ` of a periodic orbit there are
a diffeomorphism `e = Φ` from an open neighbourhood `U` of `γ(S¹)` onto an open subset of `ℝ^ι`, and a smooth `𝐉 : ℝ^ι → End(ℝ × ℝ^ι)` with
`𝐉(Φ(q)) ∘ (id × DΦ(q)) = (id × DΦ(q)) ∘ J̃(q)` for `q ∈ U`. -/
theorem exists_orbitTube [T2Space Q] (hn : 2 ≤ n) (J : H.CompatibleJ) {P : PeriodicOrbit E Q} (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q}
    (hγ : γ ∈ P.reps) (hι : Fintype.card ι = finrank ℝ E) :
    ∃ (c : OrbitChart E (γ.1 : S¹ → Q) ι) (e : OpenPartialHomeomorph Q (ι → ℝ)) (A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι),
      e.source = c.U ∧ ⇑e = c.Φ ∧ ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ∞ e.symm e.target ∧ ContDiff ℝ ∞ A ∧ c.Extends J A := by
  obtain ⟨φ, hφγ⟩ := lemma_18_13_std (J := J) hP γ hγ
  have hcard : Fintype.card (Option (Fin (n - 1) × Fin 2)) = Fintype.card ι := by
    rw [hι, H.dim, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega
  let σ := Fintype.equivOfCardEq hcard
  let i₀ : Fin (n - 1) × Fin 2 := (⟨0, by omega⟩, 0)
  let e : OpenPartialHomeomorph Q (ι → ℝ) := φ.φ.trans (stdTubeHomeo σ i₀)
  have hsrc : ∀ q, q ∈ e.source ↔ q ∈ φ.φ.source ∧ -2 < (φ.φ q).2 i₀ := fun q => by
    rw [OpenPartialHomeomorph.trans_source]; rfl
  have hloop : ∀ t, φ.φ (γ.1 t) = (t, 0) := fun t => by rw [← hφγ]; exact φ.apply_loop t
  have hopen : IsOpen {y : ℝ × GWMemoir.StdE (n - 1) | -2 < y.2 i₀} := isOpen_lt continuous_const (by fun_prop)
  refine exists_extends J ?_ e (fun t => (hsrc _).2 ⟨?_, ?_⟩) (fun q hq => ContMDiffAt.contMDiffWithinAt ?_) fun x hx => ContMDiffAt.contMDiffWithinAt ?_
  · rw [← hφγ]
    exact φ.φ.continuousOn_symm.comp_continuous (continuous_id.prodMk continuous_const) φ.axis
  · rw [← hφγ]; exact φ.φ.map_target (φ.axis t)
  · rw [hloop]; norm_num
  · -- `Φ` is smooth
    obtain ⟨h1, h2⟩ := (hsrc q).1 hq
    obtain ⟨t, ht⟩ := surjective_coeCircle (φ.φ q).1
    let y : ℝ × GWMemoir.StdE (n - 1) := (t, (φ.φ q).2)
    have hy : covMap y = φ.φ q := Prod.ext ht rfl
    have hyd : y ∈ φ.dom := by change covMap y ∈ φ.φ.target; rw [hy]; exact φ.φ.map_source h1
    have hyq : φ.lift y = q := by change φ.φ.symm (covMap y) = q; rw [hy]; exact φ.φ.left_inv h1
    obtain ⟨s, s1, s2, s3⟩ := exists_smooth_section (φ.lift_smooth hyd) (φ.bij y hyd)
    rw [hyq] at s1 s2 s3
    have h3 : ∀ᶠ q' in 𝓝 q, s q' ∈ φ.dom := s1.continuousAt.eventually (φ.isOpen_dom.mem_nhds (by rw [s2]; exact hyd))
    refine (((contDiff_stdTubeLift σ i₀).contMDiff.contMDiffAt (x := s q)).comp q s1).congr_of_eventuallyEq ?_
    filter_upwards [s3, h3] with q' a1 a2
    change stdTube σ i₀ (φ.φ q') = stdTube σ i₀ (covMap (s q'))
    congr 1
    have a3 : φ.φ (φ.φ.symm (covMap (s q'))) = covMap (s q') := φ.φ.right_inv a2
    rw [← a3]; exact congrArg φ.φ a1.symm
  · -- `Φ⁻¹` is smooth
    have hq := e.map_target hx
    obtain ⟨h1, h2⟩ := (hsrc _).1 hq
    have hx' : φ.φ (e.symm x) = stdTubeInv σ i₀ x := φ.φ.right_inv hx.2
    obtain ⟨t, ht⟩ := surjective_coeCircle (stdTubeInv σ i₀ x).1
    let y : ℝ × GWMemoir.StdE (n - 1) := (t, (stdTubeInv σ i₀ x).2)
    have hy : covMap y = stdTubeInv σ i₀ x := Prod.ext ht rfl
    have hyd : y ∈ φ.dom := by change covMap y ∈ φ.φ.target; rw [hy]; exact hx.2
    have hy2 : -2 < y.2 i₀ := by rw [hx'] at h2; exact h2
    have hyx : stdTubeLift σ i₀ y = x := by rw [stdTubeLift, hy]; exact stdTube_stdTubeInv x
    obtain ⟨s, s1, s2, s3⟩ := exists_smooth_section (E := ι → ℝ) ((contDiff_stdTubeLift σ i₀).contMDiff.contMDiffAt (x := y))
      (by rw [mapD, mfderiv_eq_fderiv]; exact bijective_stdTubeLift hy2)
    rw [hyx] at s1 s2 s3
    have h3 : ∀ᶠ x' in 𝓝 x, -2 < (s x').2 i₀ := s1.continuousAt.eventually (hopen.mem_nhds (by rw [s2]; exact hy2))
    have h4 : ContMDiffAt 𝓘(ℝ, ℝ × GWMemoir.StdE (n - 1)) 𝓘(ℝ, E) ∞ φ.lift (s x) := by rw [s2]; exact φ.lift_smooth hyd
    refine (h4.comp x s1).congr_of_eventuallyEq ?_
    filter_upwards [s3, h3] with x' a1 a2
    change φ.φ.symm (stdTubeInv σ i₀ x') = φ.φ.symm (covMap (s x'))
    congr 1
    refine (congrArg (stdTubeInv σ i₀) a1.symm).trans ?_
    exact stdTubeInv_stdTube (σ := σ) (i₀ := i₀) (y := covMap (s x')) a2

/-- **`dim Q = 1` is excluded**: a loop has no immersion in `ℝ¹`.  So the hypothesis `n ≥ 2` cannot be omitted. -/
theorem not_nonempty_orbitChart [T2Space Q] {γ : S¹ → Q} (hγ : IsEmbeddedLoop E γ) (hι : Fintype.card ι = 1) : ¬Nonempty (OrbitChart E γ ι) := fun ⟨c⟩ => by
  classical
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.1 hι
  have h1 := (c.contDiff_hat hγ).differentiable (by simp)
  have h2 : Differentiable ℝ fun u => c.hat u i := fun u => differentiableAt_pi.1 (h1 u) i
  obtain ⟨u, -, hu⟩ := exists_deriv_eq_zero (f := fun u => c.hat u i) zero_lt_one h2.continuous.continuousOn
    (by have := c.hat_add_one 0; rw [zero_add] at this; simp only [this])
  refine c.deriv_hat_ne_zero hγ u (funext fun j => ?_)
  rw [hi j]
  exact (hasDerivAt_pi.1 (h1 u).hasDerivAt i).deriv.symm.trans hu

end Tube

end SFT.Fredholm
