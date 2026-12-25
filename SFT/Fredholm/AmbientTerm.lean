import SFT.Fredholm.LinearizedMap

/-!
# The term of order zero of the linearized Cauchy–Riemann operator, in the ambient space

Hofer–Wysocki–Zehnder, *Properties of pseudoholomorphic curves in symplectisations III*, §2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field
Theory* (arXiv 1808.07147), §6.3 and Lecture 11.1.

`Φ : Q → ℝ^ι` is a proper embedding; `𝐉` and `pr` are extensions of `J̃` and of a projection onto the tangent spaces (`Ambient`). At `v = Φ(q)`:

* `aP v = id × pr v`, `aK v = 𝐉(v) aP v`: the projection onto the image of `T(ℝ × Q)`, and its complex structure.
* `zA v w h = aP v (𝐉 (D aP(w) h) + D𝐉(h) w)`. For a map `U = (a, Φ ∘ u)` and `h = aP h` this is the term of order zero in
  `aP (dh(v) + 𝐉 dh(jv) + D𝐉(h) dU(jv))`, with `w = dU(jv)`.
* `zB v (w₁, w₂) = ¼ (zA v w₂ - aK v zA v w₁)`: half of its complex anti-linear part, with `w₁ = dU(v)`, `w₂ = dU(jv)`.
* `fderiv_aP_symm`: `(D aP(h)) w = (D aP(w)) h` for tangent vectors `h`, `w` (the second fundamental form is symmetric).
* **`zB_eq`**: if `T + 𝐉(v) w = 0` for tangent vectors `T`, `w`, then `zB v (T, w) h = ½ zA v w h` for tangent vectors `h`: at a holomorphic map nothing
  is lost by taking the anti-linear part.
* **`zB_loop`**: the constants `(b, λ (Φ ∘ q)'(t))` are in the kernel of the limit operator.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open SFT.Orbit

noncomputable section

namespace SFT.Fredholm.Ambient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)

/-! ## 1. The projection and the complex structure -/

/-- The projection `id × pr v` of `ℝ × ℝ^ι`. -/
def aP (v : ι → ℝ) : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) := idProd (𝒜.pr v)

/-- The complex structure on its image, extended by `0`. -/
def aK (v : ι → ℝ) : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) := (𝒜.A v).comp (𝒜.aP v)

theorem contDiff_aP : ContDiff ℝ ∞ 𝒜.aP := AsymMap.contDiff_idProd'.comp 𝒜.smooth_pr

theorem contDiff_aK : ContDiff ℝ ∞ 𝒜.aK := 𝒜.smooth_A.clm_comp 𝒜.contDiff_aP

/-- The vector `(a, TΦ ξ)`. -/
def tv (Φ : Q → ι → ℝ) (q : Q) (a : ℝ) (ξ : E) : ℝ × (ι → ℝ) := (a, tanMap E Φ q ξ)

variable {q : Q}

lemma aP_tv (a : ℝ) (ξ : E) : 𝒜.aP (Φ q) (tv Φ q a ξ) = tv Φ q a ξ := by
  rw [aP, tv, idProd_apply, 𝒜.pr_tan]

lemma exists_tv (w : ℝ × (ι → ℝ)) : ∃ (a : ℝ) (ξ : E), 𝒜.aP (Φ q) w = tv Φ q a ξ := by
  obtain ⟨ξ, hξ⟩ := 𝒜.pr_mem q w.2
  exact ⟨w.1, ξ, by rw [aP, idProd_apply, hξ, tv]⟩

lemma exists_tv_of {w : ℝ × (ι → ℝ)} (h : 𝒜.aP (Φ q) w = w) : ∃ (a : ℝ) (ξ : E), w = tv Φ q a ξ := by
  obtain ⟨a, ξ, h'⟩ := 𝒜.exists_tv (q := q) w
  exact ⟨a, ξ, by rw [← h', h]⟩

lemma A_tv (a : ℝ) (ξ : E) : 𝒜.A (Φ q) (tv Φ q a ξ) = tv Φ q (J.Jtilde q (a, ξ)).1 (J.Jtilde q (a, ξ)).2 := 𝒜.ext_A q a ξ

lemma A_A_tv (a : ℝ) (ξ : E) : 𝒜.A (Φ q) (𝒜.A (Φ q) (tv Φ q a ξ)) = -tv Φ q a ξ := by
  rw [A_tv, A_tv, Prod.mk.eta, J.Jtilde_Jtilde]
  exact Prod.ext rfl (map_neg _ _)

lemma aP_aP (w : ℝ × (ι → ℝ)) : 𝒜.aP (Φ q) (𝒜.aP (Φ q) w) = 𝒜.aP (Φ q) w := by
  obtain ⟨a, ξ, h⟩ := 𝒜.exists_tv (q := q) w
  rw [h, aP_tv]

lemma aP_aK (w : ℝ × (ι → ℝ)) : 𝒜.aP (Φ q) (𝒜.aK (Φ q) w) = 𝒜.aK (Φ q) w := by
  obtain ⟨a, ξ, h⟩ := 𝒜.exists_tv (q := q) w
  rw [aK, ContinuousLinearMap.comp_apply, h, A_tv, aP_tv]

lemma aK_aP (w : ℝ × (ι → ℝ)) : 𝒜.aK (Φ q) (𝒜.aP (Φ q) w) = 𝒜.aK (Φ q) w := by
  rw [aK, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, aP_aP]

lemma aK_aK (w : ℝ × (ι → ℝ)) : 𝒜.aK (Φ q) (𝒜.aK (Φ q) w) = -𝒜.aP (Φ q) w := by
  obtain ⟨a, ξ, h⟩ := 𝒜.exists_tv (q := q) w
  have h1 : 𝒜.aK (Φ q) w = 𝒜.A (Φ q) (tv Φ q a ξ) := by rw [aK, ContinuousLinearMap.comp_apply, h]
  have h2 : 𝒜.aK (Φ q) (𝒜.aK (Φ q) w) = 𝒜.A (Φ q) (𝒜.aP (Φ q) (𝒜.aK (Φ q) w)) := rfl
  rw [h2, aP_aK, h1, A_A_tv, h]

lemma aK_of {w : ℝ × (ι → ℝ)} (h : 𝒜.aP (Φ q) w = w) : 𝒜.aK (Φ q) w = 𝒜.A (Φ q) w := by rw [aK, ContinuousLinearMap.comp_apply, h]

/-! ## 2. Derivatives along `Q` -/

include 𝒜 in
theorem hasMFDerivAt_emb (q : Q) : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) Φ q (tanMap E Φ q) :=
  ((𝒜.emb.contMDiff _).mdifferentiableAt (by simp)).hasMFDerivAt

include 𝒜 in
/-- A smooth function which is constant on `Φ(Q)` has the derivative `0` along it. -/
theorem fderiv_const {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : (ι → ℝ) → Y} (hg : ContDiff ℝ ∞ g) {c : Y} (h : ∀ q, g (Φ q) = c)
    (q : Q) (ξ : E) : fderiv ℝ g (Φ q) (tanMap E Φ q ξ) = 0 := by
  have h1 := ((hg.differentiable (by simp) (Φ q)).hasFDerivAt.hasMFDerivAt).comp q (𝒜.hasMFDerivAt_emb q)
  have h2 : g ∘ Φ = fun _ => c := funext h
  rw [h2] at h1
  exact congrArg (fun L : E →L[ℝ] Y => L ξ) (hasMFDerivAt_unique h1 (hasMFDerivAt_const c q))

/-- `D aP`, as a linear map in the direction. -/
def dP (v : ι → ℝ) : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) := (fderiv ℝ 𝒜.aP v).comp (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))

/-- `D𝐉`, as a linear map in the direction. -/
def dA (v : ι → ℝ) : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) := (fderiv ℝ 𝒜.A v).comp (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))

lemma dP_apply (v : ι → ℝ) (h : ℝ × (ι → ℝ)) : 𝒜.dP v h = fderiv ℝ 𝒜.aP v h.2 := rfl
lemma dA_apply (v : ι → ℝ) (h : ℝ × (ι → ℝ)) : 𝒜.dA v h = fderiv ℝ 𝒜.A v h.2 := rfl

lemma dA_eq (v : ι → ℝ) (h w : ℝ × (ι → ℝ)) : 𝒜.dA v h w = 𝒜.zerF (v, w) h := rfl

theorem contDiff_dP : ContDiff ℝ ∞ 𝒜.dP := (𝒜.contDiff_aP.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

theorem contDiff_dA : ContDiff ℝ ∞ 𝒜.dA := (𝒜.smooth_A.fderiv_right (m := ∞) (by simp)).clm_comp contDiff_const

lemma hasFDerivAt_aP (v : ι → ℝ) : HasFDerivAt 𝒜.aP (fderiv ℝ 𝒜.aP v) v := (𝒜.contDiff_aP.differentiable (by simp) v).hasFDerivAt
lemma hasFDerivAt_A (v : ι → ℝ) : HasFDerivAt 𝒜.A (fderiv ℝ 𝒜.A v) v := (𝒜.smooth_A.differentiable (by simp) v).hasFDerivAt

/-- `aP (D aP(h)) aP = 0`, for `h` tangent. -/
lemma aP_dP {h w : ℝ × (ι → ℝ)} (hh : 𝒜.aP (Φ q) h = h) (hw : 𝒜.aP (Φ q) w = w) : 𝒜.aP (Φ q) (𝒜.dP (Φ q) h w) = 0 := by
  obtain ⟨a, ξ, rfl⟩ := 𝒜.exists_tv_of hh
  have h1 := 𝒜.fderiv_const (g := fun v => 𝒜.aP v (𝒜.aP v w) - 𝒜.aP v w) (c := 0)
    ((𝒜.contDiff_aP.clm_apply (𝒜.contDiff_aP.clm_apply contDiff_const)).sub (𝒜.contDiff_aP.clm_apply contDiff_const))
    (fun q => by rw [aP_aP, sub_self]) q ξ
  have h2 := (𝒜.hasFDerivAt_aP (Φ q)).clm_apply (hasFDerivAt_const w (Φ q))
  have h3 := ((𝒜.hasFDerivAt_aP (Φ q)).clm_apply h2).sub h2
  have h3' : HasFDerivAt (fun v => 𝒜.aP v (𝒜.aP v w) - 𝒜.aP v w) _ (Φ q) := h3
  rw [h3'.fderiv] at h1
  simp only [_root_.sub_apply, _root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, _root_.zero_apply, map_zero, zero_add, hw] at h1
  simpa [dP_apply, tv] using h1

/-- **The second fundamental form is symmetric.** -/
theorem fderiv_aP_symm {h w : ℝ × (ι → ℝ)} (hh : 𝒜.aP (Φ q) h = h) (hw : 𝒜.aP (Φ q) w = w) : 𝒜.dP (Φ q) h w = 𝒜.dP (Φ q) w h := by
  obtain ⟨a, ξ, rfl⟩ := 𝒜.exists_tv_of hh
  obtain ⟨b, η, rfl⟩ := 𝒜.exists_tv_of hw
  set κ := extChartAt 𝓘(ℝ, E) q with hκ
  set x := κ q
  let ψ : E → ι → ℝ := fun y => Φ (κ.symm y)
  have hx : κ.symm x = q := extChartAt_to_inv q
  have hψ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ ψ y := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) q] with y hy
    exact contMDiffAt_iff_contDiffAt.1 ((𝒜.emb.contMDiff _).comp y
      ((contMDiffOn_extChartAt_symm q y hy).contMDiffAt ((isOpen_extChartAt_target q).mem_nhds hy)))
  have hx' := hψ.self_of_nhds
  have h0 : fderiv ℝ ψ x = tanMap E Φ q := by
    have h1 : tanMap E Φ q = fderivWithin ℝ ψ (range 𝓘(ℝ, E)) x := (𝒜.hasMFDerivAt_emb q).mdifferentiableAt.mfderiv
    rw [h1, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
  have h2 : ∀ᶠ y in 𝓝 x, ∀ ζ, 𝒜.pr (ψ y) (fderiv ℝ ψ y ζ) = fderiv ℝ ψ y ζ := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) q] with y hy ζ
    have h3 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) κ.symm y :=
      ((contMDiffOn_extChartAt_symm q y hy).contMDiffAt ((isOpen_extChartAt_target q).mem_nhds hy)).mdifferentiableAt (n := ∞) (by simp)
    have h4 : HasFDerivAt ψ ((tanMap E Φ (κ.symm y)).comp (show E →L[ℝ] E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) κ.symm y)) y :=
      ((𝒜.hasMFDerivAt_emb (κ.symm y)).comp y h3.hasMFDerivAt).hasFDerivAt
    rw [h4.fderiv]
    exact 𝒜.pr_tan _ _
  have key : ∀ ξ η, fderiv ℝ 𝒜.pr (Φ q) (tanMap E Φ q ξ) (tanMap E Φ q η) + 𝒜.pr (Φ q) (fderiv ℝ (fderiv ℝ ψ) x ξ η) = fderiv ℝ (fderiv ℝ ψ) x ξ η := fun ξ η => by
    have h3 : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) x) x := ((hx'.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    have h4 := h3.clm_apply (hasFDerivAt_const η x)
    have h5 : HasFDerivAt (fun y => 𝒜.pr (ψ y)) ((fderiv ℝ 𝒜.pr (ψ x)).comp (fderiv ℝ ψ x)) x :=
      (𝒜.smooth_pr.differentiable (by simp) _).hasFDerivAt.comp x (hx'.differentiableAt (by simp)).hasFDerivAt
    have h6 := (h5.clm_apply h4).congr_of_eventuallyEq (f₁ := fun y => fderiv ℝ ψ y η) (h2.mono fun y hy => (hy η).symm)
    have h7 := congrArg (fun L : E →L[ℝ] (ι → ℝ) => L ξ) (h4.unique h6)
    have h8 : ψ x = Φ q := congrArg Φ hx
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, _root_.zero_apply, map_zero, zero_add, h0, h8] at h7
    rw [add_comm]; exact h7.symm
  have hs := (hx'.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 (le_top (a := (2 : ℕ∞))))).eq ξ η
  have h9 : fderiv ℝ 𝒜.pr (Φ q) (tanMap E Φ q ξ) (tanMap E Φ q η) = fderiv ℝ 𝒜.pr (Φ q) (tanMap E Φ q η) (tanMap E Φ q ξ) := by
    rw [eq_sub_of_add_eq (key ξ η), eq_sub_of_add_eq (key η ξ), hs]
  have h10 : ∀ (u : ι → ℝ) (w : ℝ × (ι → ℝ)), fderiv ℝ 𝒜.aP (Φ q) u w = (0, fderiv ℝ 𝒜.pr (Φ q) u w.2) := fun u w => by
    have h1 := (𝒜.hasFDerivAt_aP (Φ q)).clm_apply (hasFDerivAt_const w (Φ q))
    have h2 := (hasFDerivAt_const w.1 (Φ q)).prodMk (((𝒜.smooth_pr.differentiable (by simp) (Φ q)).hasFDerivAt).clm_apply (hasFDerivAt_const w.2 (Φ q)))
    have h3 : (fun v => 𝒜.aP v w) = fun v => (w.1, 𝒜.pr v w.2) := funext fun v => idProd_apply _ _
    rw [h3] at h1
    simpa using congrArg (fun L : (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) => L u) (h1.unique h2)
  rw [dP_apply, dP_apply, h10, h10]
  exact congrArg _ h9

/-! ## 3. The term of order zero -/

/-- `w ↦ (h ↦ aP (𝐉 (D aP(w) h) + D𝐉(h) w))`. -/
def zA (v : ι → ℝ) (w : ℝ × (ι → ℝ)) : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) := (𝒜.aP v).comp ((𝒜.A v).comp (𝒜.dP v w) + (𝒜.dA v).flip w)

lemma zA_apply (v : ι → ℝ) (w h : ℝ × (ι → ℝ)) : 𝒜.zA v w h = 𝒜.aP v (𝒜.A v (𝒜.dP v w h) + 𝒜.dA v h w) := rfl

lemma zA_add (v : ι → ℝ) (w w' : ℝ × (ι → ℝ)) : 𝒜.zA v (w + w') = 𝒜.zA v w + 𝒜.zA v w' := ContinuousLinearMap.ext fun h => by
  simp only [zA_apply, map_add, _root_.add_apply]; abel

lemma zA_smul (v : ι → ℝ) (c : ℝ) (w : ℝ × (ι → ℝ)) : 𝒜.zA v (c • w) = c • 𝒜.zA v w := ContinuousLinearMap.ext fun h => by
  simp only [zA_apply, map_smul, _root_.smul_apply, map_add, smul_add]

lemma zA_neg (v : ι → ℝ) (w : ℝ × (ι → ℝ)) : 𝒜.zA v (-w) = -𝒜.zA v w := by rw [← neg_one_smul ℝ w, zA_smul, neg_one_smul]

theorem contDiff_zA : ContDiff ℝ ∞ fun p : (ι → ℝ) × ℝ × (ι → ℝ) => 𝒜.zA p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : (ι → ℝ) × ℝ × (ι → ℝ) => 𝒜.dP p.1 p.2 := (𝒜.contDiff_dP.comp contDiff_fst).clm_apply contDiff_snd
  have h2 : ContDiff ℝ ∞ fun p : (ι → ℝ) × ℝ × (ι → ℝ) => 𝒜.zerF p := 𝒜.contDiff_zerF
  have h3 : ContDiff ℝ ∞ fun p : (ι → ℝ) × ℝ × (ι → ℝ) => (𝒜.A p.1).comp (𝒜.dP p.1 p.2) := (𝒜.smooth_A.comp contDiff_fst).clm_comp h1
  have h4 := (𝒜.contDiff_aP.comp (contDiff_fst (E := ι → ℝ) (F := ℝ × (ι → ℝ)))).clm_comp (h3.add h2)
  exact h4

/-- Half of the complex anti-linear part. -/
def zB (v : ι → ℝ) (w : (ℝ × (ι → ℝ)) × (ℝ × (ι → ℝ))) : ℝ × (ι → ℝ) →L[ℝ] ℝ × (ι → ℝ) := (1 / 4 : ℝ) • (𝒜.zA v w.2 - (𝒜.aK v).comp (𝒜.zA v w.1))

theorem contDiff_zB : ContDiff ℝ ∞ fun p : (ι → ℝ) × (ℝ × (ι → ℝ)) × (ℝ × (ι → ℝ)) => 𝒜.zB p.1 p.2 := by
  have h1 : ContDiff ℝ ∞ fun p : (ι → ℝ) × (ℝ × (ι → ℝ)) × (ℝ × (ι → ℝ)) => 𝒜.zA p.1 p.2.2 :=
    𝒜.contDiff_zA.comp (f := fun p : (ι → ℝ) × (ℝ × (ι → ℝ)) × (ℝ × (ι → ℝ)) => (p.1, p.2.2)) (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))
  have h2 : ContDiff ℝ ∞ fun p : (ι → ℝ) × (ℝ × (ι → ℝ)) × (ℝ × (ι → ℝ)) => 𝒜.zA p.1 p.2.1 :=
    𝒜.contDiff_zA.comp (f := fun p : (ι → ℝ) × (ℝ × (ι → ℝ)) × (ℝ × (ι → ℝ)) => (p.1, p.2.1)) (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
  have h3 : ContDiff ℝ ∞ fun p : (ι → ℝ) × (ℝ × (ι → ℝ)) × (ℝ × (ι → ℝ)) => (𝒜.aK p.1).comp (𝒜.zA p.1 p.2.1) := (𝒜.contDiff_aK.comp contDiff_fst).clm_comp h2
  have h4 := (h1.sub h3).const_smul (1 / 4 : ℝ)
  exact h4

/-- **At a holomorphic map** nothing is lost by taking the anti-linear part: if `T + 𝐉 w = 0`, then `zB (T, w) = ½ zA w` on tangent vectors. -/
theorem zB_eq {T w h : ℝ × (ι → ℝ)} (hT : 𝒜.aP (Φ q) T = T) (hw : 𝒜.aP (Φ q) w = w) (e : T + 𝒜.A (Φ q) w = 0) (hh : 𝒜.aP (Φ q) h = h) :
    𝒜.zB (Φ q) (T, w) h = (1 / 2 : ℝ) • 𝒜.zA (Φ q) w h := by
  have hw' : w = 𝒜.A (Φ q) T := by
    obtain ⟨a, ξ, hξ⟩ := 𝒜.exists_tv_of hw
    rw [eq_neg_of_add_eq_zero_left e, map_neg, hξ, A_A_tv, neg_neg]
  obtain ⟨b, η, hη⟩ := 𝒜.exists_tv_of hh
  have dP := (𝒜.hasFDerivAt_aP (Φ q)).clm_apply (hasFDerivAt_const T (Φ q))
  have dA := (𝒜.hasFDerivAt_A (Φ q)).clm_apply dP
  have sP : ContDiff ℝ ∞ fun v => 𝒜.aP v T := 𝒜.contDiff_aP.clm_apply contDiff_const
  have sA : ContDiff ℝ ∞ fun v => 𝒜.A v (𝒜.aP v T) := 𝒜.smooth_A.clm_apply sP
  set N := 𝒜.dP (Φ q) h T with hN
  set D := 𝒜.A (Φ q) N + 𝒜.dA (Φ q) h T with hD
  have hN0 : 𝒜.aP (Φ q) N = 0 := 𝒜.aP_dP hh hT
  -- the derivative of `𝐉² = -1`
  have h1 : 𝒜.dA (Φ q) h w = -𝒜.A (Φ q) D - N := by
    have h1 := 𝒜.fderiv_const (g := fun v => 𝒜.A v (𝒜.A v (𝒜.aP v T)) + 𝒜.aP v T) (c := 0) ((𝒜.smooth_A.clm_apply sA).add sP)
      (fun q => by obtain ⟨a, ξ, h⟩ := 𝒜.exists_tv (q := q) T; rw [h, A_A_tv, neg_add_cancel]) q η
    have h3 : HasFDerivAt (fun v => 𝒜.A v (𝒜.A v (𝒜.aP v T)) + 𝒜.aP v T) _ (Φ q) := ((𝒜.hasFDerivAt_A (Φ q)).clm_apply dA).add dP
    rw [h3.fderiv] at h1
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, _root_.zero_apply, map_zero, zero_add, hT, ← hw'] at h1
    have h4 : 𝒜.A (Φ q) D + 𝒜.dA (Φ q) h w + N = 0 := by rw [hD, hN, hη]; exact h1
    rw [← sub_eq_zero, ← h4]; abel
  -- the derivative of `aP 𝐉 aP T = 𝐉 aP T`
  have h2 : 𝒜.dP (Φ q) h w = D - 𝒜.aP (Φ q) D := by
    have h1 := 𝒜.fderiv_const (g := fun v => 𝒜.aP v (𝒜.A v (𝒜.aP v T)) - 𝒜.A v (𝒜.aP v T)) (c := 0) ((𝒜.contDiff_aP.clm_apply sA).sub sA)
      (fun q => by obtain ⟨a, ξ, h⟩ := 𝒜.exists_tv (q := q) T; rw [h, A_tv, aP_tv, sub_self]) q η
    have h3 : HasFDerivAt (fun v => 𝒜.aP v (𝒜.A v (𝒜.aP v T)) - 𝒜.A v (𝒜.aP v T)) _ (Φ q) := ((𝒜.hasFDerivAt_aP (Φ q)).clm_apply dA).sub dA
    rw [h3.fderiv] at h1
    simp only [_root_.sub_apply, _root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, _root_.zero_apply, map_zero, zero_add, hT, ← hw'] at h1
    have h4 : 𝒜.aP (Φ q) D + 𝒜.dP (Φ q) h w - D = 0 := by rw [hD, hN, hη]; exact h1
    rw [← sub_eq_zero, ← h4]; abel
  have h3 : 𝒜.zA (Φ q) T h = 𝒜.aP (Φ q) D := by rw [zA_apply, 𝒜.fderiv_aP_symm hT hh]
  have h4 : 𝒜.zA (Φ q) w h = -𝒜.aK (Φ q) D := by
    rw [zA_apply, 𝒜.fderiv_aP_symm hw hh, h1, h2, map_sub, map_add, map_sub, map_sub, map_neg, hN0,
      show 𝒜.A (Φ q) (𝒜.aP (Φ q) D) = 𝒜.aK (Φ q) D from rfl, aP_aK]
    abel
  rw [zB, _root_.smul_apply, _root_.sub_apply, ContinuousLinearMap.comp_apply, h3, aK_aP, h4, sub_eq_add_neg, ← two_smul ℝ, smul_smul]
  norm_num

/-- **The constants are in the kernel of the limit operator**: `½ aK h' + zB h = 0` for `h(t) = (b, λ (Φ ∘ q)'(t))`, if `t ↦ q(t)` solves
`(A, 0) + J̃(0, q') = 0`. -/
theorem zB_loop {A : ℝ} {γ : ℝ → Q} {g : ℝ → ι → ℝ} (hg : ∀ t, g t = Φ (γ t)) (hs : ContDiff ℝ ∞ g) (ht : ∀ t, 𝒜.aP (g t) (0, deriv g t) = (0, deriv g t))
    (e : ∀ t, ((A, 0) : ℝ × (ι → ℝ)) + 𝒜.A (g t) (0, deriv g t) = 0) (b l t : ℝ) :
    (1 / 2 : ℝ) • 𝒜.aK (g t) (0, l • deriv (deriv g) t) + 𝒜.zB (g t) ((A, 0), (0, deriv g t)) (b, l • deriv g t) = 0 := by
  have hd : HasDerivAt g (deriv g t) t := (hs.differentiable (by simp) t).hasDerivAt
  have hs' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hs).2
  have hdd : HasDerivAt (deriv g) (deriv (deriv g) t) t := (hs'.differentiable (by simp) t).hasDerivAt
  set w : ℝ × (ι → ℝ) := (0, deriv g t) with hw
  set w' : ℝ × (ι → ℝ) := (0, deriv (deriv g) t) with hw'
  have hw1 : HasDerivAt (fun t => ((0 : ℝ), deriv g t)) w' t := (hasDerivAt_const t (0 : ℝ)).prodMk hdd
  -- the derivatives of the two equations
  have h1 : 𝒜.dA (g t) w w + 𝒜.A (g t) w' = 0 := by
    have h2 := (((𝒜.hasFDerivAt_A (g t)).comp_hasDerivAt t hd).clm_apply hw1).const_add ((A, 0) : ℝ × (ι → ℝ))
    have h3 : (fun t => ((A, 0) : ℝ × (ι → ℝ)) + 𝒜.A (g t) (0, deriv g t)) = fun _ => 0 := funext e
    have h4 : HasDerivAt (fun t => ((A, 0) : ℝ × (ι → ℝ)) + 𝒜.A (g t) (0, deriv g t)) _ t := h2
    rw [h3] at h4
    exact h4.unique (hasDerivAt_const t _)
  have h2 : 𝒜.dP (g t) w w + 𝒜.aP (g t) w' = w' := by
    have h2 := ((𝒜.hasFDerivAt_aP (g t)).comp_hasDerivAt t hd).clm_apply hw1
    have h3 : HasDerivAt (fun t => 𝒜.aP (g t) (0, deriv g t)) _ t := h2
    rw [funext ht] at h3
    exact h3.unique hw1
  have hb : 𝒜.aP (g t) (b, l • deriv g t) = (b, l • deriv g t) := by
    have h3 := congrArg Prod.snd (ht t)
    rw [aP, idProd_apply] at h3 ⊢
    rw [map_smul]; exact Prod.ext rfl (congrArg (l • ·) h3)
  have ezA : 𝒜.zA (g t) w (b, l • deriv g t) = l • 𝒜.zA (g t) w w := by
    have h3 : 𝒜.dP (g t) w (b, l • deriv g t) = l • 𝒜.dP (g t) w w := by
      have h4 := 𝒜.fderiv_aP_symm (q := γ t) (h := w) (w := (b, l • deriv g t)) (by rw [← hg]; exact ht t) (by rw [← hg]; exact hb)
      rw [← hg] at h4
      rw [h4, dP_apply, dP_apply, map_smul, _root_.smul_apply]
    have h4 : 𝒜.dA (g t) (b, l • deriv g t) = l • 𝒜.dA (g t) w := by rw [dA_apply, dA_apply, map_smul]
    rw [zA_apply, zA_apply, h3, h4, _root_.smul_apply, map_smul, ← smul_add, map_smul]
  have e1 : ((0 : ℝ), l • deriv (deriv g) t) = l • w' := Prod.ext (by simp [hw']) rfl
  have hT : 𝒜.aP (Φ (γ t)) ((A, 0) : ℝ × (ι → ℝ)) = (A, 0) := by
    have h3 := 𝒜.aP_tv (q := γ t) A (0 : E)
    rwa [tv, map_zero] at h3
  have e2 := 𝒜.zB_eq (q := γ t) (T := (A, 0)) (w := w) (h := (b, l • deriv g t)) hT (by rw [← hg]; exact ht t) (by rw [← hg]; exact e t) (by rw [← hg]; exact hb)
  rw [← hg] at e2
  rw [e2, ezA, e1, map_smul, ← smul_add, ← smul_add]
  suffices h : 𝒜.aK (g t) w' + 𝒜.zA (g t) w w = 0 by rw [h, smul_zero, smul_zero]
  have h6 : 𝒜.aK (g t) w' = 𝒜.aP (g t) (𝒜.A (g t) (𝒜.aP (g t) w')) := by
    have h7 := 𝒜.aP_aK (q := γ t) w'
    rw [← hg] at h7; exact h7.symm
  rw [h6, zA_apply, ← map_add, ← add_assoc, ← map_add, add_comm (𝒜.aP (g t) w'), h2, add_comm (𝒜.A (g t) w'), h1, map_zero]

end SFT.Fredholm.Ambient
