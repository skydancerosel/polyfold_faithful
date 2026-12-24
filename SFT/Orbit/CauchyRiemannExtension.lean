import SFT.Orbit.ProperRetraction
import SFT.PeriodicOrbit
import SFT.Symplectization

/-!
# Extension of an `ℝ`-invariant almost complex structure on `ℝ × Q` to `ℝ × V`

Fish–Hofer, Notes II, 3.7.1, 3.8 and Appendix E, (E.3); blueprint 14.4, 15.2.

`Q` is a manifold without boundary modelled on `E` and `φ : Q → V` a proper embedding into a finite-dimensional vector space
(`SFT.IsProperEmbedding`); `Q` need not be compact.  An `ℝ`-invariant field of endomorphisms of `T(ℝ × Q)` is a map
`A : Q → End(ℝ × E)`, with `T_qQ = E` read in the chart at `q`, as in `SFT.CompatibleJ.Jtilde`.

* `IsSmoothCyl A`: the expressions of `A` in the charts are smooth.
* **`exists_contDiff_extension_cyl`**: such an `A` extends to a smooth `𝐉 : V → End(ℝ × V)`, i.e.
  `𝐉(φ(q)) ∘ T(id × φ) = T(id × φ) ∘ A(q)`.
* **`CylJ R`**: the `ℝ`-invariant almost complex structures with `J(1, 0) = (0, R)`, `R` a vector field.  The invariant hyperplane
  of the source is determined by `J`: `CylJ.H`, the `v ∈ T_qQ` with `J(0, v) ∈ 0 × T_qQ`; it is `J`-invariant (`CylJ.mem_H`) and
  complementary to `ℝR` (`CylJ.isCompl_H`).
* `CompatibleJ.toCylJ`: the almost complex structure (39) of the Lectures, that is (E.3) of Notes II, for the Reeb vector field;
  `CompatibleJ.toCylJ_H`: then `H = ξ`.
* **`CylJ.exists_extension`**: the smooth extension `𝐉`, and along every solution of `dγ/dt = τ R(γ)`, with `γ̂ = φ ∘ γ`,
  `(kτ, 0) + 𝐉(γ̂(u)) (0, k γ̂'(u)) = 0`.  With `τ = T/k` this says that the orbit cylinder `q(s, t) = (Ts + c, γ̂(kt + m))` satisfies
  `∂_s q + 𝐉(q) ∂_t q = 0`.

## Reading of 3.7.1

The text has `J̃(T, 0, 0) = (0, -kR, 0)`.  As we read it this does not agree with (E.3), and with it the orbit cylinder does not solve
the equation: `CylJ.cylinder_eq_iff` shows that for `J(1, 0) = (0, X)` the cylinder over a solution of `dγ/dt = (T/k) R(γ)`
is a solution if and only if `X = R` along `γ`.  We take `J(1, 0) = (0, R)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace SFT

/-! ## 1. Smooth fields of endomorphisms -/

section IdProd

variable {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- `id × T : ℝ × A → ℝ × B`. -/
def idProd (T : A →L[ℝ] B) : ℝ × A →L[ℝ] ℝ × B :=
  (ContinuousLinearMap.inl ℝ ℝ B).comp (ContinuousLinearMap.fst ℝ ℝ A) +
    (ContinuousLinearMap.inr ℝ ℝ B).comp (T.comp (ContinuousLinearMap.snd ℝ ℝ A))

@[simp] theorem idProd_apply (T : A →L[ℝ] B) (x : ℝ × A) : idProd T x = (x.1, T x.2) := by
  simp [idProd]

theorem idProd_comp (S : B →L[ℝ] C) (T : A →L[ℝ] B) : idProd (S.comp T) = (idProd S).comp (idProd T) := by
  refine ContinuousLinearMap.ext fun x => ?_
  simp only [ContinuousLinearMap.comp_apply, idProd_apply]

theorem contDiffAt_idProd {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : X → A →L[ℝ] B} {x : X}
    (h : ContDiffAt ℝ ∞ T x) : ContDiffAt ℝ ∞ (fun x => SFT.idProd (T x)) x :=
  contDiffAt_const.add (contDiffAt_const.clm_comp (h.clm_comp contDiffAt_const))

end IdProd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An `ℝ`-invariant field of endomorphisms of `T(ℝ × Q)`, read in the chart at `q`. -/
def cylChart (A : Q → ℝ × E →L[ℝ] ℝ × E) (q : Q) (y : E) : ℝ × E →L[ℝ] ℝ × E :=
  (idProd (coframeAt q ((extChartAt 𝓘(ℝ, E) q).symm y))).comp ((A ((extChartAt 𝓘(ℝ, E) q).symm y)).comp
    (idProd (frameAt q ((extChartAt 𝓘(ℝ, E) q).symm y))))

/-- Smoothness: the expressions in the charts are smooth. -/
def IsSmoothCyl (A : Q → ℝ × E →L[ℝ] ℝ × E) : Prop :=
  ∀ q, ContDiffOn ℝ ∞ (cylChart A q) (extChartAt 𝓘(ℝ, E) q).target

theorem mfderiv_extChartAt_eq {q p : Q} (hp : p ∈ (chartAt E q).source) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) q) p = coframeAt (E := E) q p := by
  have h := mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, E)) (x := p) (y := q) hp
  have e : (extChartAt 𝓘(ℝ, E) q : Q → E) = chartAt E q := by
    funext x; simp
  rw [e]; exact h

/-- **The extension of an `ℝ`-invariant field of endomorphisms** (blueprint 15.2). -/
theorem exists_contDiff_extension_cyl [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] {φ : Q → V}
    (hφ : IsProperEmbedding E φ) {A : Q → ℝ × E →L[ℝ] ℝ × E} (hA : IsSmoothCyl A) :
    ∃ J : V → ℝ × V →L[ℝ] ℝ × V, ContDiff ℝ ∞ J ∧ ∀ (q : Q) (a : ℝ) (v : E),
      J (φ q) (a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) φ q v) =
        ((A q (a, v)).1, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) φ q (A q (a, v)).2) := by
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · exact ⟨0, contDiff_const, fun x => hQ.elim x⟩
  obtain ⟨O, π, hO, h1, h2, h3⟩ := exists_open_retraction hφ
  have hπ : ∀ p, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ π (φ p) := fun p => h3.contMDiffAt (hO.mem_nhds (h1 p))
  let dφ : Q → E →L[ℝ] V := fun p => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) φ p
  let dπ : Q → V →L[ℝ] E := fun p => mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) π (φ p)
  have hφd : ∀ p, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, V) φ p (dφ p) := fun p =>
    (hφ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have hπd : ∀ p, HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E) π (φ p) (dπ p) := fun p =>
    ((hπ p).mdifferentiableAt (by simp)).hasMFDerivAt
  -- `Dπ ∘ Dφ = id`
  have h4 : ∀ p v, dπ p (dφ p v) = v := fun p v => by
    have a1 := (hπd p).comp p (hφd p)
    have a2 : π ∘ φ = id := funext h2
    rw [a2] at a1
    have a3 := hasMFDerivAt_unique a1 (hasMFDerivAt_id p)
    exact congrArg (fun L : E →L[ℝ] E => L v) a3
  -- the field on `Q` with values in `End(ℝ × V)`
  let G : Q → ℝ × V →L[ℝ] ℝ × V := fun p => (idProd (dφ p)).comp ((A p).comp (idProd (dπ p)))
  have hG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × V →L[ℝ] ℝ × V) ∞ G := by
    intro q
    set ψ := extChartAt 𝓘(ℝ, E) q
    have hs : (chartAt E q).source ∈ 𝓝 q := (chartAt E q).open_source.mem_nhds (mem_chart_source E q)
    have hψ : ∀ p ∈ (chartAt E q).source, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ p (coframeAt (E := E) q p) := fun p hp => by
      rw [← mfderiv_extChartAt_eq hp]
      exact (contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) (n := ∞) hp |>.mdifferentiableAt (by simp)).hasMFDerivAt
    -- `φ ∘ ψ⁻¹`
    have b1 : ∀ p ∈ (chartAt E q).source, ContDiffAt ℝ ∞ (φ ∘ ψ.symm) (ψ p) := fun p hp => by
      have c1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ.symm ψ.target := contMDiffOn_extChartAt_symm q
      have c2 := c1.contMDiffAt ((isOpen_extChartAt_target q).mem_nhds (extChartAt_mem_target hp))
      exact ((hφ.contMDiff.contMDiffAt).comp _ c2).contDiffAt
    have b2 : ∀ p ∈ (chartAt E q).source, dφ p = (fderiv ℝ (φ ∘ ψ.symm) (ψ p)).comp (coframeAt q p) := fun p hp => by
      have c1 := ((b1 p hp).differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.comp p (hψ p hp)
      have c2 : (φ ∘ ψ.symm) ∘ ψ =ᶠ[𝓝 p] φ := by
        filter_upwards [(chartAt E q).open_source.mem_nhds hp] with x hx
        exact congrArg φ (symm_extChartAt hx)
      exact hasMFDerivAt_unique (hφd p) (c1.congr_of_eventuallyEq c2.symm)
    -- `ψ ∘ π`
    have b3 : ContDiffAt ℝ ∞ (ψ ∘ π) (φ q) := by
      have c1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ (π (φ q)) := by
        rw [h2]; exact contMDiffAt_extChartAt
      exact (c1.comp _ (hπ q)).contDiffAt
    have b4 : ∀ p ∈ (chartAt E q).source, dπ p = (frameAt q p).comp (fderiv ℝ (ψ ∘ π) (φ p)) := fun p hp => by
      have c0 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (π (φ p)) (coframeAt (E := E) q p) := by
        rw [h2]; exact hψ p hp
      have c2 : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ ∘ π) (φ p) ((coframeAt (E := E) q p).comp (dπ p) : V →L[ℝ] E) :=
        c0.comp (φ p) (hπd p)
      have c1 : fderiv ℝ (ψ ∘ π) (φ p) = (coframeAt (E := E) q p).comp (dπ p) :=
        HasFDerivAt.fderiv (𝕜 := ℝ) (E := V) (F := E) c2.hasFDerivAt
      rw [c1]
      refine ContinuousLinearMap.ext fun v => ?_
      exact (frameAt_coframeAt hp _).symm
    -- the expression of `G`
    have b5 : G =ᶠ[𝓝 q] fun p => (idProd (fderiv ℝ (φ ∘ ψ.symm) (ψ p))).comp
        ((cylChart A q (ψ p)).comp (idProd (fderiv ℝ (ψ ∘ π) (φ p)))) := by
      filter_upwards [hs] with p hp
      simp only [G, cylChart]
      rw [b2 p hp, b4 p hp, idProd_comp, idProd_comp, show ψ.symm (ψ p) = p from symm_extChartAt hp]
      rfl
    refine ContMDiffAt.congr_of_eventuallyEq ?_ b5
    have hψq : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ q := contMDiffAt_extChartAt
    have d1 : ContDiffAt ℝ ∞ (fun y => (idProd (fderiv ℝ (φ ∘ ψ.symm) y)).comp (cylChart A q y)) (ψ q) :=
      (contDiffAt_idProd ((b1 q (mem_chart_source E q)).fderiv_right (m := ∞) le_rfl)).clm_comp
        ((hA q).contDiffAt ((isOpen_extChartAt_target q).mem_nhds (mem_extChartAt_target q)))
    have d2 : ContDiffAt ℝ ∞ (fun z => idProd (fderiv ℝ (ψ ∘ π) z)) (φ q) :=
      contDiffAt_idProd (b3.fderiv_right (m := ∞) le_rfl)
    have d3 := d1.contMDiffAt.comp q hψq
    have d4 := d2.contMDiffAt.comp q hφ.contMDiff.contMDiffAt
    have d5 := d3.clm_comp d4
    exact d5
  obtain ⟨J, hJ, e⟩ := exists_contDiff_extension hφ hG
  refine ⟨J, hJ, fun q a v => ?_⟩
  rw [e]
  change (idProd (dφ q)) (A q (idProd (dπ q) (a, dφ q v))) = _
  rw [idProd_apply, idProd_apply]
  simp only [h4]
  rfl

/-! ## 2. The almost complex structures -/

/-- **An `ℝ`-invariant almost complex structure `J` on `ℝ × Q` with `J(1, 0) = (0, R)`** (blueprint 14.4). -/
structure CylJ (R : VField E Q) where
  /-- the endomorphisms of `T_{(a,q)}(ℝ × Q) = ℝ × T_qQ` -/
  J : Q → ℝ × E →L[ℝ] ℝ × E
  smooth : IsSmoothCyl J
  sq : ∀ q x, J q (J q x) = -x
  one : ∀ q, J q (1, 0) = (0, R q)

namespace CylJ

variable {R : VField E Q} (A : CylJ R)

/-- `J(0, R) = (-1, 0)`. -/
theorem apply_reeb (q : Q) : A.J q (0, R q) = (-1, 0) := by
  rw [← A.one, A.sq]; ext <;> simp

/-- The invariant hyperplane: the `v ∈ T_qQ` with `J(0, v) ∈ 0 × T_qQ`. -/
def H (q : Q) : Submodule ℝ E :=
  LinearMap.ker ((ContinuousLinearMap.fst ℝ ℝ E).comp ((A.J q).comp (ContinuousLinearMap.inr ℝ ℝ E))).toLinearMap

theorem mem_H_iff {q : Q} {v : E} : v ∈ A.H q ↔ (A.J q (0, v)).1 = 0 := Iff.rfl

/-- `J` maps `0 × H` into itself. -/
theorem mem_H {q : Q} {v : E} (hv : v ∈ A.H q) : ∃ w ∈ A.H q, A.J q (0, v) = (0, w) := by
  have h1 : A.J q (0, v) = (0, (A.J q (0, v)).2) := Prod.ext (A.mem_H_iff.1 hv) rfl
  refine ⟨(A.J q (0, v)).2, ?_, h1⟩
  rw [mem_H_iff, ← h1, A.sq]; simp

/-- `T_qQ = ℝR ⊕ H`. -/
theorem isCompl_H (q : Q) : IsCompl (Submodule.span ℝ {R q}) (A.H q) := by
  have h0 : ∀ c : ℝ, (A.J q (0, c • R q)).1 = -c := fun c => by
    rw [show ((0 : ℝ), c • R q) = c • ((0 : ℝ), R q) by simp, map_smul, A.apply_reeb]; simp
  refine IsCompl.of_le (fun v ⟨h1, h2⟩ => ?_) fun v _ => ?_
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h1
    have h3 := A.mem_H_iff.1 h2
    rw [h0] at h3
    rw [neg_eq_zero.1 h3, zero_smul]; exact Submodule.zero_mem _
  · set c := (A.J q (0, v)).1
    have h1 : v = (-c) • R q + (v + c • R q) := by rw [neg_smul]; abel
    rw [h1]
    refine Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) ?_
    rw [mem_H_iff, show ((0 : ℝ), v + c • R q) = (0, v) + (0, c • R q) by simp, map_add, Prod.fst_add, h0]
    exact add_neg_cancel c

/-- **The extension to `ℝ × V` and the equation on the orbit cylinders** (blueprint 14.4, 15.2).  Along a solution of
`dγ/dt = τ R(γ)` the curve `γ̂ = φ ∘ γ` satisfies `(kτ, 0) + 𝐉(γ̂) (0, k γ̂') = 0`, for every `k`. -/
theorem exists_extension [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] {φ : Q → V} (hφ : IsProperEmbedding E φ) :
    ∃ J : V → ℝ × V →L[ℝ] ℝ × V, ContDiff ℝ ∞ J ∧
      (∀ (q : Q) (a : ℝ) (v : E), J (φ q) (a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) φ q v) =
        ((A.J q (a, v)).1, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) φ q (A.J q (a, v)).2)) ∧
      ∀ (γ : ℝ → Q) (τ : ℝ), IsCurveOn (fun q => τ • R q) γ univ → ∀ k u : ℝ,
        ((k * τ, 0) : ℝ × V) + J (φ (γ u)) (0, k • deriv (fun u => φ (γ u)) u) = 0 := by
  obtain ⟨J, hJ, e⟩ := exists_contDiff_extension_cyl hφ A.smooth
  refine ⟨J, hJ, e, fun γ τ hγ k u => ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : E →L[ℝ] V, D = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) φ (γ u) := ⟨_, rfl⟩
  have h1 : deriv (fun u => φ (γ u)) u = D (τ • R (γ u)) := by
    rw [hD]; exact (hasDerivAt_comp_curve hφ hγ u).deriv
  have h2 : J (φ (γ u)) (0, D ((k * τ) • R (γ u))) =
      ((A.J (γ u) (0, (k * τ) • R (γ u))).1, D (A.J (γ u) (0, (k * τ) • R (γ u))).2) := by
    rw [hD]; exact e (γ u) 0 _
  have h3 : A.J (γ u) (0, (k * τ) • R (γ u)) = (-(k * τ), 0) := by
    rw [show ((0 : ℝ), (k * τ) • R (γ u)) = (k * τ) • ((0 : ℝ), R (γ u)) by simp, map_smul, A.apply_reeb]
    simp
  rw [h1, ← map_smul, smul_smul, h2, h3]
  simp
where
  hasDerivAt_comp_curve {φ : Q → V} (hφ : IsProperEmbedding E φ) {γ : ℝ → Q} {τ : ℝ}
      (hγ : IsCurveOn (fun q => τ • R q) γ univ) (u : ℝ) :
      HasDerivAt (fun u => φ (γ u)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) φ (γ u) (τ • R (γ u))) u := by
    have h1 := (hγ u (mem_univ u)).hasMFDerivAt univ_mem
    have h2 := (hφ.contMDiff.contMDiffAt.mdifferentiableAt (x := γ u) (by simp)).hasMFDerivAt.comp u h1
    obtain ⟨D, hD⟩ : ∃ D : E →L[ℝ] V, D = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) φ (γ u) := ⟨_, rfl⟩
    rw [← hD] at h2
    have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (fun u => φ (γ u)) u
        (D.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (τ • R (γ u)))) := h2
    have h3 : HasFDerivAt (fun u => φ (γ u)) (D.comp ((1 : ℝ →L[ℝ] ℝ).smulRight (τ • R (γ u)))) u := h4.hasFDerivAt
    have h5 : HasDerivAt (fun u => φ (γ u)) (D (τ • R (γ u))) u := h3.hasDerivAt.congr_deriv (by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, _root_.one_apply_eq_self, one_smul])
    rw [hD] at h5
    exact h5

/-- **The normalization** (reading of 3.7.1): let `A² = -1` and `A(1, 0) = (0, X)`.  For `T ≠ 0` the equation
`(T, 0) + A (0, T R) = 0` of the cylinder over an orbit of `R` holds if and only if `X = R`. -/
theorem cylinder_eq_iff {A : ℝ × E →L[ℝ] ℝ × E} (hA : ∀ x, A (A x) = -x) {X R : E} (hX : A (1, 0) = (0, X)) {T : ℝ}
    (hT : T ≠ 0) : ((T, 0) : ℝ × E) + A (0, T • R) = 0 ↔ X = R := by
  have e1 : ((0 : ℝ), T • R) = T • ((0 : ℝ), R) := by simp
  have e2 : A (0, X) = (-1, 0) := by rw [← hX, hA]; ext <;> simp
  constructor
  · intro h
    have h1 : T • (((1, 0) : ℝ × E) + A (0, R)) = 0 := by
      rw [smul_add, ← map_smul, ← e1, ← h]; simp
    have h2 := (smul_eq_zero.1 h1).resolve_left hT
    have h3 := congrArg A h2
    rw [map_add, hA, hX, map_zero] at h3
    have h4 := congrArg Prod.snd h3
    simp only [Prod.snd_add, Prod.snd_neg, Prod.snd_zero] at h4
    exact add_neg_eq_zero.1 h4
  · rintro rfl
    rw [e1, map_smul, e2]; simp

end CylJ

/-! ## 3. The structures of a stable Hamiltonian structure -/

section Reeb

variable [FiniteDimensional ℝ E] {n : ℕ} {H : StableHamiltonian E Q n}

namespace StableHamiltonian

/-- **The structure (39), respectively (E.3)**, defined by a compatible complex structure on `ξ`. -/
def CompatibleJ.toCylJ (J : H.CompatibleJ) : CylJ H.reeb where
  J := J.Jtilde
  smooth q := by
    have h1 := H.smooth_lam q
    have h2 := H.isSmoothField_reeb q
    have h3 := J.smooth q
    have h4 : ContDiffOn ℝ ∞ (fun y => (ContinuousLinearMap.inl ℝ ℝ E).comp
        (-((oneL E (formChart H.lam q y)).comp (ContinuousLinearMap.snd ℝ ℝ E))) + (ContinuousLinearMap.inr ℝ ℝ E).comp
        ((ContinuousLinearMap.fst ℝ ℝ E).smulRight (fieldChart H.reeb q y) +
          (endChart J.J q y).comp (ContinuousLinearMap.snd ℝ ℝ E))) (extChartAt 𝓘(ℝ, E) q).target := by
      have c1 : ContDiffOn ℝ ∞ (fun y => oneL E (formChart H.lam q y)) (extChartAt 𝓘(ℝ, E) q).target :=
        (oneL E).contDiff.comp_contDiffOn h1
      have c2 : ContDiffOn ℝ ∞ (fun y => (ContinuousLinearMap.fst ℝ ℝ E).smulRight (fieldChart H.reeb q y))
          (extChartAt 𝓘(ℝ, E) q).target :=
        ((ContinuousLinearMap.smulRightL ℝ (ℝ × E) E (ContinuousLinearMap.fst ℝ ℝ E)).contDiff).comp_contDiffOn h2
      have c3 := (c1.clm_comp (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ E))).neg
      have c4 := c2.add (h3.clm_comp (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ E)))
      exact (contDiffOn_const.clm_comp c3).add (contDiffOn_const.clm_comp c4)
    refine h4.congr fun y hy => ?_
    set p := (extChartAt 𝓘(ℝ, E) q).symm y with hp
    have hps : p ∈ (chartAt E q).source := by
      have := (extChartAt 𝓘(ℝ, E) q).map_target hy
      rwa [extChartAt_source] at this
    refine ContinuousLinearMap.ext fun x => ?_
    have e1 : formChart H.lam q y ![x.2] = H.lam p ![frameAt q p x.2] := by
      rw [← chartForm_one_at H.lam hps, hp, (extChartAt 𝓘(ℝ, E) q).right_inv hy]
    have e2 : endChart J.J q y x.2 = coframeAt q p (J.J p (frameAt q p x.2)) := rfl
    have e3 : fieldChart H.reeb q y = coframeAt q p (H.reeb p) := rfl
    have e4 : cylChart J.Jtilde q y x = idProd (coframeAt q p) (J.Jtilde p (idProd (frameAt q p) x)) := rfl
    rw [e4, idProd_apply, idProd_apply, J.Jtilde_apply]
    simp only [_root_.add_apply, _root_.neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, oneL_apply, e1, e2, e3, map_add, map_smul]
    refine Prod.ext ?_ ?_ <;> simp
  sq := J.Jtilde_Jtilde
  one q := by
    rw [J.Jtilde_apply]
    have h : H.lam q ![(0 : E)] = 0 := by rw [← oneL_apply, map_zero]
    simp [h]

/-- The invariant hyperplane is `ξ`. -/
theorem CompatibleJ.toCylJ_H (J : H.CompatibleJ) (q : Q) : J.toCylJ.H q = H.xi q := by
  ext v
  rw [CylJ.mem_H_iff, H.mem_xi]
  change (J.Jtilde q (0, v)).1 = 0 ↔ _
  rw [J.Jtilde_apply]; exact neg_eq_zero

end StableHamiltonian

/-- **Along a periodic orbit `([γ], T, k)` of the Reeb vector field** the extension satisfies
`(T, 0) + 𝐉(γ̂(u)) (0, k γ̂'(u)) = 0`, `γ̂ = φ ∘ γ`, for every `γ ∈ [γ]`. -/
theorem IsReebOrbit.exists_extension [FiniteDimensional ℝ V] (J : H.CompatibleJ) {φ : Q → V}
    (hφ : IsProperEmbedding E φ) : ∃ JV : V → ℝ × V →L[ℝ] ℝ × V, ContDiff ℝ ∞ JV ∧
      (∀ (q : Q) (a : ℝ) (v : E), JV (φ q) (a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) φ q v) =
        ((J.Jtilde q (a, v)).1, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) φ q (J.Jtilde q (a, v)).2)) ∧
      ∀ P : PeriodicOrbit E Q, IsReebOrbit H P → ∀ γ ∈ P.reps, ∀ u : ℝ,
        ((P.T, 0) : ℝ × V) + JV (φ (γ.1 u)) (0, (P.k : ℝ) • deriv (fun u : ℝ => φ (γ.1 u)) u) = 0 := by
  obtain ⟨JV, h1, h2, h3⟩ := J.toCylJ.exists_extension hφ
  refine ⟨JV, h1, h2, fun P hP γ hγ u => ?_⟩
  have h4 := h3 (fun u : ℝ => γ.1 u) P.minPeriod (hP γ hγ) P.k u
  rwa [P.k_mul_minPeriod] at h4

end Reeb

end SFT
