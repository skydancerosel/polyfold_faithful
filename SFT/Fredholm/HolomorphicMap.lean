import SFT.Fredholm.LinearizedMap

/-!
# The linearization along a holomorphic map does not depend on the projections

Let `𝐏` be a smooth extension of a field of projections of `ℝ^ι` onto the tangent spaces of `Φ(Q)` (`SFT.Fredholm.Ambient`).

* `Ambient.fderiv_pr_symm`: `(D𝐏 X) Y = (D𝐏 Y) X` for `X`, `Y` tangent to `Φ(Q)`: this is the second fundamental form.
* **`AsymMap.lin_eq_of_isHol`**: if `∂_s ũ + J̃(ũ) ∂_t ũ = 0`, then `∂_s h + 𝐉 ∂_t h + (D𝐉 h) ∂_t ũ` is tangent to `ℝ × Q` for every section `h` of
  `ũ^* T(ℝ × Q)`.  So the projection in `D_u` can be omitted, and `D_u` does not depend on the choice of `𝐏`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Module
open scoped Manifold ContDiff
open SFT.Orbit SFT.Filler

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Fredholm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {Pm Pp : PeriodicOrbit E Q}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : ComplexStr F} {φm φp : SpecialCoord J J₀}
  {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}

/-- A smooth curve-wise derivative: `Φ ∘ ψ`, `ψ` the inverse of the chart at `q`. -/
theorem Ambient.exists_param (𝒜 : Ambient J Φ) (q : Q) : ∃ (f : E → ι → ℝ) (e : E) (W : E → E →L[ℝ] E) (r : E → Q), ContDiffAt ℝ ∞ f e ∧ (∀ᶠ y in 𝓝 e, f y = Φ (r y)) ∧ r e = q ∧
    (∀ᶠ y in 𝓝 e, fderiv ℝ f y = (tanMap E Φ (r y)).comp (W y)) ∧ Surjective (W e) := by
  let c := extChartAt 𝓘(ℝ, E) q
  have ht : c.target ∈ 𝓝 (c q) := extChartAt_target_mem_nhds q
  have ho : IsOpen c.target := isOpen_extChartAt_target q
  have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target := contMDiffOn_extChartAt_symm q
  have hd : ∀ y ∈ c.target, HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y) := fun y hy =>
    ((h1.contMDiffAt (ho.mem_nhds hy)).mdifferentiableAt (by simp)).hasMFDerivAt
  refine ⟨fun y => Φ (c.symm y), c q, fun y => (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y), c.symm,
    ((𝒜.emb.contMDiff.contMDiffAt.comp (c q) (h1.contMDiffAt ht))).contDiffAt, Eventually.of_forall fun _ => rfl, extChartAt_to_inv q, ?_, ?_⟩
  · filter_upwards [ho.mem_nhds (mem_of_mem_nhds ht)] with y hy
    have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) Φ (c.symm y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) Φ (c.symm y)) :=
      ((𝒜.emb.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 : HasFDerivAt (fun y => Φ (c.symm y)) ((tanMap E Φ (c.symm y)).comp (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm y)) y := (h2.comp y (hd y hy)).hasFDerivAt
    exact h3.fderiv
  · have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) c q (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c q) :=
      ((contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (n := ∞) (x := q)).mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := (hd (c q) (mem_of_mem_nhds ht)).comp q h2
    have h4 : c.symm ∘ c =ᶠ[𝓝 q] id := by filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) q] with y hy using c.left_inv hy
    have h5 := hasMFDerivAt_unique (h3.congr_of_eventuallyEq h4.symm) (hasMFDerivAt_id q)
    exact fun v => ⟨(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c q v : E), congrArg (fun L : E →L[ℝ] E => L v) h5⟩

/-- **The symmetry of the second fundamental form.** -/
theorem Ambient.fderiv_pr_symm (𝒜 : Ambient J Φ) (q : Q) (ξ η : E) :
    fderiv ℝ 𝒜.pr (Φ q) (tanMap E Φ q ξ) (tanMap E Φ q η) = fderiv ℝ 𝒜.pr (Φ q) (tanMap E Φ q η) (tanMap E Φ q ξ) := by
  obtain ⟨f, e, W, r, h1, h2, h3, h4, h5⟩ := 𝒜.exists_param q
  have hfe : f e = Φ q := by rw [h2.self_of_nhds, h3]
  have hd : ∀ v, fderiv ℝ f e v = tanMap E Φ q (W e v) := fun v => by rw [h4.self_of_nhds, h3]; rfl
  have h6 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) e) e := ((h1.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h7 : HasFDerivAt (fun y => 𝒜.pr (f y)) ((fderiv ℝ 𝒜.pr (f e)).comp (fderiv ℝ f e)) e :=
    ((𝒜.smooth_pr.differentiable (by simp) _).hasFDerivAt).comp e (h1.differentiableAt (by simp)).hasFDerivAt
  have key : ∀ v w : E, fderiv ℝ 𝒜.pr (f e) (fderiv ℝ f e v) (fderiv ℝ f e w) = fderiv ℝ (fderiv ℝ f) e v w - 𝒜.pr (f e) (fderiv ℝ (fderiv ℝ f) e v w) := fun v w => by
    have a1 := h7.clm_apply (h6.clm_apply (hasFDerivAt_const w e))
    have a2 : (fun y => 𝒜.pr (f y) (fderiv ℝ f y w)) =ᶠ[𝓝 e] fun y => fderiv ℝ f y w := by
      filter_upwards [h2, h4] with y b1 b2
      rw [b1, b2]; exact 𝒜.pr_tan _ _
    have a3 := (a1.congr_of_eventuallyEq a2.symm).unique (h6.clm_apply (hasFDerivAt_const w e))
    have a4 := congrArg (fun L : E →L[ℝ] (ι → ℝ) => L v) a3
    simp at a4
    exact eq_sub_of_add_eq' a4
  have hs : ∀ v w, fderiv ℝ (fderiv ℝ f) e v w = fderiv ℝ (fderiv ℝ f) e w v := fun v w =>
    (h1.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))).eq v w
  obtain ⟨v, rfl⟩ := h5 ξ
  obtain ⟨w, rfl⟩ := h5 η
  rw [← hd, ← hd, ← hfe, key, key, hs]

/-- The derivative of a function which vanishes on `Φ(Q)`, in a tangential direction. -/
theorem Ambient.fderiv_eq_zero (𝒜 : Ambient J Φ) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : (ι → ℝ) → V} (hG : Differentiable ℝ G)
    (h0 : ∀ q, G (Φ q) = 0) (q : Q) (η : E) : fderiv ℝ G (Φ q) (tanMap E Φ q η) = 0 := by
  have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) Φ q (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) Φ q) := ((𝒜.emb.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := (hG (Φ q)).hasFDerivAt.hasMFDerivAt.comp q h2
  have h4 : G ∘ Φ = fun _ => 0 := funext h0
  rw [h4] at h3
  exact congrArg (fun L : E →L[ℝ] V => L η) (hasMFDerivAt_unique h3 (hasMFDerivAt_const (0 : V) q))

namespace Ambient

variable (𝒜 : Ambient J Φ)

/-- The projection of `ℝ × ℝ^ι`. -/
def prT (y : ι → ℝ) : Tgt ι →L[ℝ] Tgt ι := idProd (𝒜.pr y)

theorem contDiff_prT : ContDiff ℝ ∞ 𝒜.prT := AsymMap.contDiff_idProd'.comp 𝒜.smooth_pr

theorem prT_mem (q : Q) (w : Tgt ι) : ∃ η : E, 𝒜.prT (Φ q) w = (w.1, tanMap E Φ q η) := by
  obtain ⟨η, h⟩ := 𝒜.pr_mem q w.2
  exact ⟨η, by rw [prT, idProd_apply, h]⟩

theorem prT_tan (q : Q) (b : ℝ) (η : E) : 𝒜.prT (Φ q) (b, tanMap E Φ q η) = (b, tanMap E Φ q η) := by rw [prT, idProd_apply, 𝒜.pr_tan]

theorem fderiv_prT (y w : ι → ℝ) (z : Tgt ι) : fderiv ℝ 𝒜.prT y w z = (0, fderiv ℝ 𝒜.pr y w z.2) := by
  have h1 : HasFDerivAt (fun y => 𝒜.pr y z.2) _ y := ((𝒜.smooth_pr.differentiable (by simp) y).hasFDerivAt).clm_apply (hasFDerivAt_const z.2 y)
  have h2 : HasFDerivAt (fun y => 𝒜.prT y z) _ y := ((𝒜.contDiff_prT.differentiable (by simp) y).hasFDerivAt).clm_apply (hasFDerivAt_const z y)
  have h3 : (fun y => 𝒜.prT y z) = fun y => (z.1, 𝒜.pr y z.2) := funext fun y => idProd_apply _ _
  rw [h3] at h2
  have h4 := congrArg (fun L : (ι → ℝ) →L[ℝ] Tgt ι => L w) (h2.unique ((hasFDerivAt_const z.1 y).prodMk h1))
  simpa using h4

/-- The symmetry, on `ℝ × TQ`. -/
theorem fderiv_prT_symm (q : Q) (b c : ℝ) (ξ η : E) :
    fderiv ℝ 𝒜.prT (Φ q) (tanMap E Φ q ξ) (b, tanMap E Φ q η) = fderiv ℝ 𝒜.prT (Φ q) (tanMap E Φ q η) (c, tanMap E Φ q ξ) := by
  rw [fderiv_prT, fderiv_prT, 𝒜.fderiv_pr_symm]

/-- `𝐉` maps tangent vectors to tangent vectors; the derivative of this. -/
theorem fderiv_A_normal (q : Q) (η : E) (w : Tgt ι) (hw : 𝒜.prT (Φ q) w = w) :
    fderiv ℝ 𝒜.A (Φ q) (tanMap E Φ q η) w - 𝒜.prT (Φ q) (fderiv ℝ 𝒜.A (Φ q) (tanMap E Φ q η) w) =
      fderiv ℝ 𝒜.prT (Φ q) (tanMap E Φ q η) (𝒜.A (Φ q) w) -
        (𝒜.A (Φ q) (fderiv ℝ 𝒜.prT (Φ q) (tanMap E Φ q η) w) - 𝒜.prT (Φ q) (𝒜.A (Φ q) (fderiv ℝ 𝒜.prT (Φ q) (tanMap E Φ q η) w))) := by
  have dA : HasFDerivAt 𝒜.A (fderiv ℝ 𝒜.A (Φ q)) (Φ q) := (𝒜.smooth_A.differentiable (by simp) _).hasFDerivAt
  have dP : HasFDerivAt 𝒜.prT (fderiv ℝ 𝒜.prT (Φ q)) (Φ q) := (𝒜.contDiff_prT.differentiable (by simp) _).hasFDerivAt
  have d1 := dA.clm_apply (dP.clm_apply (hasFDerivAt_const w (Φ q)))
  have d2 := (dP.clm_apply d1).sub d1
  have h0 : ∀ q', 𝒜.prT (Φ q') (𝒜.A (Φ q') (𝒜.prT (Φ q') w)) - 𝒜.A (Φ q') (𝒜.prT (Φ q') w) = 0 := fun q' => by
    obtain ⟨ξ, h⟩ := 𝒜.prT_mem q' w
    rw [h, 𝒜.ext_A, prT_tan, sub_self]
  have hG : Differentiable ℝ fun y => 𝒜.prT y (𝒜.A y (𝒜.prT y w)) - 𝒜.A y (𝒜.prT y w) :=
    have a := 𝒜.smooth_A.clm_apply (𝒜.contDiff_prT.clm_apply (contDiff_const (c := w)))
    ((𝒜.contDiff_prT.clm_apply a).sub a).differentiable (by simp)
  have h1 := 𝒜.fderiv_eq_zero hG h0 q η
  have h2 : fderiv ℝ (fun y => 𝒜.prT y (𝒜.A y (𝒜.prT y w)) - 𝒜.A y (𝒜.prT y w)) (Φ q) = _ := d2.fderiv
  rw [h2] at h1
  simp [hw] at h1
  rw [← sub_eq_zero, ← neg_eq_zero, ← h1]; abel

end Ambient

namespace AsymMap

variable {δ : ℕ → ℝ} (u : AsymMap Φ δ φm Pm φp Pp) (𝒜 : Ambient J Φ)

/-- The derivatives of `ũ` are tangent to `ℝ × Q`. -/
theorem fderiv_hat (hΦ : IsProperEmbedding E Φ) (x w : ℝ × ℝ) : ∃ ξ : E, fderiv ℝ u.hat x w = (fderiv ℝ u.a x w, tanMap E Φ (u.v x) ξ) := by
  have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) Φ (u.v x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) Φ (u.v x)) := ((hΦ.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u.v x (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u.v x) := ((u.smooth_v x).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 : HasFDerivAt (fun x => Φ (u.v x)) ((tanMap E Φ (u.v x)).comp (show ℝ × ℝ →L[ℝ] E from mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u.v x)) x := (h2.comp x h1).hasFDerivAt
  have h4 : HasFDerivAt u.hat _ x := ((u.smooth_a.differentiable (by simp) x).hasFDerivAt).prodMk h3
  exact ⟨(mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u.v x w : E), by rw [h4.fderiv]; rfl⟩

/-- The derivative of a tangential section. -/
theorem fderiv_section {h : ℝ × ℝ → Tgt ι} (hh : Differentiable ℝ h) (hp : ∀ x, u.proj 𝒜 x (h x) = h x) (x w : ℝ × ℝ) :
    fderiv ℝ h x w = fderiv ℝ 𝒜.prT (Φ (u.v x)) (fderiv ℝ u.hat x w).2 (h x) + 𝒜.prT (Φ (u.v x)) (fderiv ℝ h x w) := by
  have d1 : HasFDerivAt (fun x => Φ (u.v x)) (fderiv ℝ (fun x => Φ (u.v x)) x) x := (u.lim_vp.smooth.differentiable (by simp) x).hasFDerivAt
  have d2 : HasFDerivAt u.hat _ x := ((u.smooth_a.differentiable (by simp) x).hasFDerivAt).prodMk d1
  have d3 := (((𝒜.contDiff_prT.differentiable (by simp) (Φ (u.v x))).hasFDerivAt).comp x d1).clm_apply (hh x).hasFDerivAt
  have d4 : (fun x => 𝒜.prT (Φ (u.v x)) (h x)) = h := funext hp
  have d5 := congrArg (fun L : ℝ × ℝ →L[ℝ] Tgt ι => L w) ((show HasFDerivAt (fun x => 𝒜.prT (Φ (u.v x)) (h x)) _ x from d3).fderiv)
  rw [d4] at d5
  rw [d2.fderiv]
  exact d5.trans (add_comm _ _)

/-- **For a `J̃`-holomorphic map `ũ` the projection can be omitted**: `∂_s h + 𝐉 ∂_t h + (D𝐉 h) ∂_t ũ` is tangent to `ℝ × Q` for every section `h` of
`ũ^* T(ℝ × Q)`. -/
theorem lin_eq_of_isHol (hol : ∀ x, fderiv ℝ u.hat x (1, 0) + 𝒜.A (Φ (u.v x)) (fderiv ℝ u.hat x (0, 1)) = 0) {h : ℝ × ℝ → Tgt ι} (hh : Differentiable ℝ h)
    (hp : ∀ x, u.proj 𝒜 x (h x) = h x) (x : ℝ × ℝ) :
    u.lin 𝒜 h x = fderiv ℝ h x (1, 0) + 𝒜.A (Φ (u.v x)) (fderiv ℝ h x (0, 1)) + fderiv ℝ 𝒜.A (Φ (u.v x)) (h x).2 (fderiv ℝ u.hat x (0, 1)) := by
  obtain ⟨σ, hσ⟩ := u.fderiv_hat 𝒜.emb x (1, 0)
  obtain ⟨τ, hτ⟩ := u.fderiv_hat 𝒜.emb x (0, 1)
  obtain ⟨η, hη⟩ := 𝒜.prT_mem (u.v x) (h x)
  have hη' : h x = ((h x).1, tanMap E Φ (u.v x) η) := (hp x).symm.trans hη
  have e2 : (h x).2 = tanMap E Φ (u.v x) η := congrArg Prod.snd hη'
  have a1 := u.fderiv_section 𝒜 hh hp x (1, 0)
  have a2 := u.fderiv_section 𝒜 hh hp x (0, 1)
  have a3 := 𝒜.fderiv_A_normal (u.v x) η (fderiv ℝ u.hat x (0, 1)) (by rw [hτ, 𝒜.prT_tan])
  have a4 : 𝒜.A (Φ (u.v x)) (fderiv ℝ u.hat x (0, 1)) = -fderiv ℝ u.hat x (1, 0) := eq_neg_of_add_eq_zero_right (hol x)
  have s1 : fderiv ℝ 𝒜.prT (Φ (u.v x)) (tanMap E Φ (u.v x) η) (fderiv ℝ u.hat x (1, 0)) = fderiv ℝ 𝒜.prT (Φ (u.v x)) (fderiv ℝ u.hat x (1, 0)).2 (h x) := by
    rw [hη', hσ]; exact 𝒜.fderiv_prT_symm _ _ _ _ _
  have s2 : fderiv ℝ 𝒜.prT (Φ (u.v x)) (tanMap E Φ (u.v x) η) (fderiv ℝ u.hat x (0, 1)) = fderiv ℝ 𝒜.prT (Φ (u.v x)) (fderiv ℝ u.hat x (0, 1)).2 (h x) := by
    rw [hη', hτ]; exact 𝒜.fderiv_prT_symm _ _ _ _ _
  obtain ⟨ζ, hζ⟩ := 𝒜.prT_mem (u.v x) (fderiv ℝ h x (0, 1))
  have a5 : 𝒜.prT (Φ (u.v x)) (𝒜.A (Φ (u.v x)) (𝒜.prT (Φ (u.v x)) (fderiv ℝ h x (0, 1)))) = 𝒜.A (Φ (u.v x)) (𝒜.prT (Φ (u.v x)) (fderiv ℝ h x (0, 1))) := by
    rw [hζ, 𝒜.ext_A, 𝒜.prT_tan]
  rw [a4, map_neg, s1, s2] at a3
  have a6 : 𝒜.A (Φ (u.v x)) (fderiv ℝ h x (0, 1)) = 𝒜.A (Φ (u.v x)) (fderiv ℝ 𝒜.prT (Φ (u.v x)) (fderiv ℝ u.hat x (0, 1)).2 (h x)) +
      𝒜.A (Φ (u.v x)) (𝒜.prT (Φ (u.v x)) (fderiv ℝ h x (0, 1))) := by rw [← map_add, ← a2]
  change 𝒜.prT (Φ (u.v x)) (_ + _ + fderiv ℝ 𝒜.A (Φ (u.v x)) (h x).2 (fderiv ℝ u.hat x (0, 1))) = _
  rw [e2, map_add, map_add, a6, map_add, a5]
  have a7 : 𝒜.prT (Φ (u.v x)) (fderiv ℝ h x (1, 0)) = fderiv ℝ h x (1, 0) - fderiv ℝ 𝒜.prT (Φ (u.v x)) (fderiv ℝ u.hat x (1, 0)).2 (h x) := eq_sub_of_add_eq' a1.symm
  have a8 := sub_eq_iff_eq_add.1 a3
  rw [a7]
  nth_rewrite 2 [a8]
  abel

/-- **`D_u` along a holomorphic map does not depend on the extensions `𝐉` and `𝐏`.** -/
theorem lin_unique (𝒜' : Ambient J Φ) (hol : ∀ x, fderiv ℝ u.hat x (1, 0) + 𝒜.A (Φ (u.v x)) (fderiv ℝ u.hat x (0, 1)) = 0) {h : ℝ × ℝ → Tgt ι} (hh : Differentiable ℝ h)
    (hp : ∀ x, ∃ (b : ℝ) (η : E), h x = (b, tanMap E Φ (u.v x) η)) (x : ℝ × ℝ) : u.lin 𝒜 h x = u.lin 𝒜' h x := by
  have hp1 : ∀ 𝒜 : Ambient J Φ, ∀ x, u.proj 𝒜 x (h x) = h x := fun 𝒜 x => by obtain ⟨b, η, e⟩ := hp x; rw [e]; exact 𝒜.prT_tan _ _ _
  have hA : ∀ q (b : ℝ) (η : E), 𝒜'.A (Φ q) (b, tanMap E Φ q η) = 𝒜.A (Φ q) (b, tanMap E Φ q η) := fun q b η => by rw [𝒜.ext_A, 𝒜'.ext_A]
  have hol' : ∀ x, fderiv ℝ u.hat x (1, 0) + 𝒜'.A (Φ (u.v x)) (fderiv ℝ u.hat x (0, 1)) = 0 := fun x => by
    obtain ⟨τ, hτ⟩ := u.fderiv_hat 𝒜.emb x (0, 1)
    rw [hτ, hA, ← hτ, hol]
  rw [u.lin_eq_of_isHol 𝒜 hol hh (hp1 𝒜), u.lin_eq_of_isHol 𝒜' hol' hh (hp1 𝒜')]
  obtain ⟨b, η, e⟩ := hp x
  obtain ⟨τ, hτ⟩ := u.fderiv_hat 𝒜.emb x (0, 1)
  -- the difference `𝐉' - 𝐉` vanishes on the tangent spaces
  let G : (ι → ℝ) → Tgt ι →L[ℝ] Tgt ι := fun y => (𝒜'.A y - 𝒜.A y).comp (𝒜.prT y)
  have hG : ContDiff ℝ ∞ G := (𝒜'.smooth_A.sub 𝒜.smooth_A).clm_comp 𝒜.contDiff_prT
  have g0 : ∀ q, G (Φ q) = 0 := fun q => ContinuousLinearMap.ext fun w => by
    obtain ⟨ξ, hξ⟩ := 𝒜.prT_mem q w
    simp only [G, ContinuousLinearMap.comp_apply, hξ, _root_.sub_apply, hA, sub_self, _root_.zero_apply]
  have g1 := congrArg (fun L : Tgt ι →L[ℝ] Tgt ι => L (fderiv ℝ u.hat x (0, 1))) (𝒜.fderiv_eq_zero (hG.differentiable (by simp)) g0 (u.v x) η)
  have g2 : HasFDerivAt G _ (Φ (u.v x)) := (((𝒜'.smooth_A.differentiable (by simp) _).hasFDerivAt).sub ((𝒜.smooth_A.differentiable (by simp) _).hasFDerivAt)).clm_comp
    ((𝒜.contDiff_prT.differentiable (by simp) _).hasFDerivAt)
  rw [g2.fderiv] at g1
  have t1 : 𝒜.prT (Φ (u.v x)) (fderiv ℝ u.hat x (0, 1)) = fderiv ℝ u.hat x (0, 1) := by rw [hτ, 𝒜.prT_tan]
  have s2 : fderiv ℝ 𝒜.prT (Φ (u.v x)) (tanMap E Φ (u.v x) η) (fderiv ℝ u.hat x (0, 1)) = fderiv ℝ 𝒜.prT (Φ (u.v x)) (fderiv ℝ u.hat x (0, 1)).2 (h x) := by
    rw [e, hτ]; exact 𝒜.fderiv_prT_symm _ _ _ _ _
  simp [t1, s2] at g1
  obtain ⟨ζ, hζ⟩ := 𝒜.prT_mem (u.v x) (fderiv ℝ h x (0, 1))
  have a2 := u.fderiv_section 𝒜 hh (hp1 𝒜) x (0, 1)
  have a6 : ∀ 𝒜₁ : Ambient J Φ, 𝒜₁.A (Φ (u.v x)) (fderiv ℝ h x (0, 1)) = 𝒜₁.A (Φ (u.v x)) (fderiv ℝ 𝒜.prT (Φ (u.v x)) (fderiv ℝ u.hat x (0, 1)).2 (h x)) +
      𝒜₁.A (Φ (u.v x)) (𝒜.prT (Φ (u.v x)) (fderiv ℝ h x (0, 1))) := fun 𝒜₁ => by rw [← map_add, ← a2]
  have e2 : (h x).2 = tanMap E Φ (u.v x) η := congrArg Prod.snd e
  rw [a6 𝒜, a6 𝒜', hζ, hA, e2]
  rw [← sub_eq_zero, ← neg_eq_zero, ← g1]
  abel

end AsymMap

end SFT.Fredholm
