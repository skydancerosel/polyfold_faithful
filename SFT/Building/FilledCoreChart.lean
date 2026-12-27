import SFT.Building.FilledCoreAverage
import SFT.Building.FilledCoreCoef

/-!
# The filled section on the core in one holomorphic coordinate

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

Let `φ` be a holomorphic coordinate of the surface, and let the total section be `Φ(π, φ(y)) + h(y)` near a point, with a smooth map `Φ` which depends on a parameter `π`.

* `mCh`: the map `(z, g) ↦ e_y(g)`, `y = φ⁻¹(z)`; `contDiffAt_mCh`.
* `rInv`: the maps `χ_v⁻¹` in the coordinate `φ`; `eventually_rInv`: they are smooth in `(v, z)`.
* **`crG`**: the value of `crCo` on `∂_s` as a function of `(v, π)`, `z`, `h(y)`, `D(h ∘ φ⁻¹)(z)`; **`crCo_ds_eq`**, **`contDiffAt_crG`**.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord
attribute [local instance] fintypeFreeX

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

/-! ## 1. The map `e_y` in the coordinate -/

variable (C) in
/-- The map `(z, g) ↦ e_y(g)`, `y = φ⁻¹(z)`. -/
def mCh (φ : OpenPartialHomeomorph X.Srf.S ℂ) (x : ℂ × (ℝ × (Fin X.N → ℝ))) : ℝ × (Fin X.N → ℝ) := C.S.map X.B.a (φ.symm x.1) x.2

theorem contDiffAt_mCh {φ : OpenPartialHomeomorph X.Srf.S ℂ} {c : X.Srf.S} (hφ : X.Srf.IsHolChart φ c) {x : ℂ × (ℝ × (Fin X.N → ℝ))} (hx : x.1 ∈ φ.target) (hp : φ.symm x.1 ∉ (endSystem δ X.hB).pts) : ContDiffAt ℝ ∞ (mCh C φ) x := by
  have rd : ∀ {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {g : X.Srf.S → V'}, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V') ∞ g (φ.symm x.1) → ContDiffAt ℝ ∞ (fun x : ℂ × (ℝ × (Fin X.N → ℝ)) => g (φ.symm x.1)) x := fun {V'} _ _ {g} hg =>
    ContDiffAt.comp (g := fun z : ℂ => g (φ.symm z)) (f := fun x : ℂ × (ℝ × (Fin X.N → ℝ)) => x.1) x (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := g) x.1 hg (hφ.smooth_symm _ hx))) contDiffAt_fst
  have h1 := rd (h.smooth _ hp).1
  have h2 := rd (C.S.smooth_χ.contMDiffAt (x := φ.symm x.1))
  have h3 := rd ((h.coeff 𝒜 (contDiff_id (E := Fin X.N → ℝ))).smooth _ hp)
  exact (h1.add contDiffAt_snd.fst).prodMk (C.S.F.smooth.contDiffAt.comp x (h2.prodMk (h3.prodMk contDiffAt_snd.snd)))

/-! ## 2. The maps `χ_v⁻¹` in the coordinate -/

variable (X) in
/-- The maps `χ_v⁻¹` in the coordinate `φ`. -/
def rInv (φ : OpenPartialHomeomorph X.Srf.S ℂ) (x : X.VS × ℂ) : ℂ →L[ℝ] ℂ := holRead X.Srf X.Srf φ φ (fun x : X.VS × X.Srf.S => x.2) (fun x => shiftInv X.Srf.j (X.strJ x.1) x.2) x

/-- They are smooth in `(v, z)`. -/
theorem eventually_rInv (D : X.FormData) {p : X.Sp 0} (hp : p ∈ X.O) {φ : OpenPartialHomeomorph X.Srf.S ℂ} {c : X.Srf.S} (hφ : X.Srf.IsHolChart φ c) {y : X.Srf.S} (hy : y ∈ φ.source) :
    ∀ᶠ x in 𝓝 (p.2, φ y), ContDiffAt ℝ ∞ (rInv X φ) x :=
  contDiffAt_holRead (smoothTangent_shiftInv (τ := fun v : X.VS => v) contDiff_id ((eventually_strJ D hp).mono fun _ h => h.1) ((eventually_strJ D hp).mono fun _ h => h.2)) (Eventually.of_forall fun _ => contMDiffAt_snd) hφ hφ hy hy

/-- `χ_v⁻¹` and `j_v χ_v⁻¹` on the vector with the coordinate `c`. -/
theorem shiftInv_vec {φ : OpenPartialHomeomorph X.Srf.S ℂ} {c : X.Srf.S} (hφ : X.Srf.IsHolChart φ c) {y : X.Srf.S} (hy : y ∈ φ.source) {v : X.VS} (hi : Injective (shiftJ X.Srf.j (X.strJ v) y)) (e : ℂ) :
    shiftInv X.Srf.j (X.strJ v) y (X.Srf.vec φ y e) = X.Srf.vec φ y (rInv X φ (v, φ y) e) ∧
      (X.strJ v).J y (shiftInv X.Srf.j (X.strJ v) y (X.Srf.vec φ y e)) = X.Srf.vec φ y (2 * (Complex.I * e) - Complex.I * rInv X φ (v, φ y) e) := by
  have h1 : shiftInv X.Srf.j (X.strJ v) y (X.Srf.vec φ y e) = X.Srf.vec φ y (rInv X φ (v, φ y) e) := by
    have e1 : rInv X φ (v, φ y) e = X.Srf.dφ φ y (shiftInv X.Srf.j (X.strJ v) y (X.Srf.vec φ y e)) := by
      simp only [rInv, holRead, φ.left_inv hy]; rfl
    rw [e1, hφ.vec_dφ hy]
  refine ⟨h1, ?_⟩
  set w := shiftInv X.Srf.j (X.strJ v) y (X.Srf.vec φ y e) with hw
  have h2 : (1 / 2 : ℝ) • (w - X.Srf.j.J y ((X.strJ v).J y w)) = X.Srf.vec φ y e := DFunLike.congr_fun (shiftJ_comp_shiftInv hi) (X.Srf.vec φ y e)
  have h3 : X.Srf.j.J y (X.Srf.j.J y ((X.strJ v).J y w)) = -(X.strJ v).J y w := DFunLike.congr_fun (X.Srf.j.sq y) _
  have h4 : X.Srf.j.J y ((X.strJ v).J y w) = w - (2 : ℝ) • X.Srf.vec φ y e := by rw [← h2, smul_smul]; norm_num
  have h5 : (X.strJ v).J y w = (2 : ℝ) • X.Srf.j.J y (X.Srf.vec φ y e) - X.Srf.j.J y w := by
    rw [← neg_eq_iff_eq_neg.2 h3.symm.symm, h4, map_sub, map_smul]; abel
  rw [h5, h1, hφ.J_vec hy, hφ.J_vec hy, map_sub, two_mul, map_add, two_smul]

/-! ## 3. The value on `∂_s` -/

section Coef

variable {M₁ : Type} [NormedAddCommGroup M₁] [NormedSpace ℝ M₁]

variable (C) in
/-- The derivative of `z ↦ e_y(Φ(π, z) + h(φ⁻¹(z)))`, for `D = D(h ∘ φ⁻¹)(z)`. -/
def dCh (φ : OpenPartialHomeomorph X.Srf.S ℂ) (Φ : M₁ × ℂ → ℝ × (Fin X.N → ℝ)) (π : M₁) (z : ℂ) (f : ℝ × (Fin X.N → ℝ)) (D : ℂ →L[ℝ] ℝ × (Fin X.N → ℝ)) : ℂ →L[ℝ] ℝ × (Fin X.N → ℝ) :=
  (fderiv ℝ (mCh C φ) (z, Φ (π, z) + f)).comp ((ContinuousLinearMap.id ℝ ℂ).prod ((fderiv ℝ Φ (π, z)).comp (ContinuousLinearMap.inr ℝ M₁ ℂ) + D))

variable (C) in
/-- **The value of the filled section on `∂_s`** as a function of `(v, π)`, `z`, `f = h(y)` and `D = D(h ∘ φ⁻¹)(z)`. -/
def crG (T : (Fin X.N → ℝ) × (Fin X.N → ℝ) × (Pr X.B → ℝ) → (ℝ × (Fin X.N → ℝ)) →L[ℝ] ℝ × (Fin X.N → ℝ)) (χ : X.Srf.S → Pr X.B → ℝ) (φ : OpenPartialHomeomorph X.Srf.S ℂ) (Φ : M₁ × ℂ → ℝ × (Fin X.N → ℝ))
    (q : (X.VS × M₁) × ℂ × (ℝ × (Fin X.N → ℝ)) × (ℂ →L[ℝ] ℝ × (Fin X.N → ℝ))) : ℝ × (Fin X.N → ℝ) :=
  T ((mCh C φ (q.2.1, Φ (q.1.2, q.2.1) + q.2.2.1)).2, emC X.L (X.B.u (φ.symm q.2.1)), χ (φ.symm q.2.1)) ((1 / 2 : ℝ) •
    (dCh C φ Φ q.1.2 q.2.1 q.2.2.1 q.2.2.2 (rInv X φ (q.1.1, q.2.1) (-2 * Real.pi * q.2.1)) +
      𝒜.aK (mCh C φ (q.2.1, Φ (q.1.2, q.2.1) + q.2.2.1)).2 (dCh C φ Φ q.1.2 q.2.1 q.2.2.1 q.2.2.2 (2 * (Complex.I * (-2 * Real.pi * q.2.1)) - Complex.I * rInv X φ (q.1.1, q.2.1) (-2 * Real.pi * q.2.1)))))

variable {φ : OpenPartialHomeomorph X.Srf.S ℂ} {c : X.Srf.S} (hφ : X.Srf.IsHolChart φ c) {Φ : M₁ × ℂ → ℝ × (Fin X.N → ℝ)}

include hφ in
/-- **The expression `crCo` on `∂_s`** for the map `W(y) = e_y(Φ(π, φ(y)) + h(y))`. -/
theorem crCo_ds_eq (T : (Fin X.N → ℝ) × (Fin X.N → ℝ) × (Pr X.B → ℝ) → (ℝ × (Fin X.N → ℝ)) →L[ℝ] ℝ × (Fin X.N → ℝ)) (χ : X.Srf.S → Pr X.B → ℝ) {y : X.Srf.S} (hy : y ∈ φ.source) (hp : y ∉ (endSystem δ X.hB).pts) {v : X.VS} (hi : Injective (shiftJ X.Srf.j (X.strJ v) y)) {π : M₁}
    (hΦ : DifferentiableAt ℝ Φ (π, φ y)) {W g : X.Srf.S → ℝ × (Fin X.N → ℝ)} (hg : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) g y) (hW : ∀ᶠ y' in 𝓝 y, W y' = C.S.map X.B.a y' (Φ (π, φ y') + g y')) :
    crCo 𝒜 T v y ((W y).2, emC X.L (X.B.u y), χ y) (X.Srf.d W y) (X.Srf.ds φ y) = crG C T χ φ Φ ((v, π), φ y, g y, (X.Srf.d g y).comp (X.Srf.vec φ y)) := by
  have hys := φ.map_source hy
  have e0 : W y = mCh C φ (φ y, Φ (π, φ y) + g y) := by rw [hW.self_of_nhds, mCh, φ.left_inv hy]
  -- the derivative of `W`
  have hd : ∀ e, X.Srf.d W y (X.Srf.vec φ y e) = dCh C φ Φ π (φ y) (g y) ((X.Srf.d g y).comp (X.Srf.vec φ y)) e := by
    have k1 : HasFDerivAt (fun z => g (φ.symm z)) ((X.Srf.d g y).comp (X.Srf.vec φ y)) (φ y) := hφ.d_vec hy hg
    have k2 : HasFDerivAt (fun z : ℂ => Φ (π, z)) ((fderiv ℝ Φ (π, φ y)).comp (ContinuousLinearMap.inr ℝ M₁ ℂ)) (φ y) :=
      hΦ.hasFDerivAt.comp (φ y) (hasFDerivAt_prodMk_right π (φ y))
    have k3 : HasFDerivAt (fun z : ℂ => (z, Φ (π, z) + g (φ.symm z))) ((ContinuousLinearMap.id ℝ ℂ).prod ((fderiv ℝ Φ (π, φ y)).comp (ContinuousLinearMap.inr ℝ M₁ ℂ) + (X.Srf.d g y).comp (X.Srf.vec φ y))) (φ y) :=
      (hasFDerivAt_id _).prodMk (k2.add k1)
    have k4 : HasFDerivAt (mCh C φ) (fderiv ℝ (mCh C φ) (φ y, Φ (π, φ y) + g y)) (φ y, Φ (π, φ y) + g (φ.symm (φ y))) := by
      rw [φ.left_inv hy]
      exact ((contDiffAt_mCh (C := C) hφ (x := (φ y, Φ (π, φ y) + g y)) hys (by rw [φ.left_inv hy]; exact hp)).differentiableAt (by simp)).hasFDerivAt
    have k5 := k4.comp (φ y) k3
    have hW' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) W y := by
      have m1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (Fin X.N → ℝ)) ((mCh C φ ∘ fun z : ℂ => (z, Φ (π, z) + g (φ.symm z))) ∘ φ) y :=
        k5.differentiableAt.mdifferentiableAt.comp y ((hφ.smooth y hy).mdifferentiableAt (by simp))
      refine m1.congr_of_eventuallyEq ?_
      filter_upwards [hW, φ.open_source.mem_nhds hy] with y' h1 h2
      rw [h1]; simp only [comp_apply, mCh, φ.left_inv h2]
    have k6 := hφ.d_vec hy hW'
    have k7 : (fun z => W (φ.symm z)) =ᶠ[𝓝 (φ y)] (mCh C φ ∘ fun z : ℂ => (z, Φ (π, z) + g (φ.symm z))) := by
      have t : Tendsto φ.symm (𝓝 (φ y)) (𝓝 y) := by have := φ.continuousAt_symm hys; rwa [ContinuousAt, φ.left_inv hy] at this
      filter_upwards [t.eventually hW, φ.open_target.mem_nhds hys] with z h1 h2
      rw [h1]; simp only [comp_apply, mCh, φ.right_inv h2]
    exact fun e => DFunLike.congr_fun (k6.unique (k5.congr_of_eventuallyEq k7)) e
  obtain ⟨r1, r2⟩ := shiftInv_vec hφ hy hi (-2 * Real.pi * φ y)
  have e1 : crCo 𝒜 T v y ((W y).2, emC X.L (X.B.u y), χ y) (X.Srf.d W y) (X.Srf.ds φ y) = T ((W y).2, emC X.L (X.B.u y), χ y) ((1 / 2 : ℝ) •
      (X.Srf.d W y (shiftInv X.Srf.j (X.strJ v) y (X.Srf.vec φ y (-2 * Real.pi * φ y))) + 𝒜.aK (W y).2 (X.Srf.d W y ((X.strJ v).J y (shiftInv X.Srf.j (X.strJ v) y (X.Srf.vec φ y (-2 * Real.pi * φ y))))))) := rfl
  rw [e1, r2, r1, hd, hd, e0, crG]
  simp only [φ.left_inv hy]

include hφ in
/-- **The value is smooth.** -/
theorem contDiffAt_crG {T : (Fin X.N → ℝ) × (Fin X.N → ℝ) × (Pr X.B → ℝ) → (ℝ × (Fin X.N → ℝ)) →L[ℝ] ℝ × (Fin X.N → ℝ)} (hT : ContDiff ℝ ∞ T) {χ : X.Srf.S → Pr X.B → ℝ} {q : (X.VS × M₁) × ℂ × (ℝ × (Fin X.N → ℝ)) × (ℂ →L[ℝ] ℝ × (Fin X.N → ℝ))}
    (hq : q.2.1 ∈ φ.target) (hp : φ.symm q.2.1 ∉ (endSystem δ X.hB).pts) (hχ : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, Pr X.B → ℝ) ∞ χ (φ.symm q.2.1)) (hr : ContDiffAt ℝ ∞ (rInv X φ) (q.1.1, q.2.1)) (hΦ : ContDiffAt ℝ ∞ Φ (q.1.2, q.2.1)) :
    ContDiffAt ℝ ∞ (crG C T χ φ Φ) q := by
  let Z := (X.VS × M₁) × ℂ × (ℝ × (Fin X.N → ℝ)) × (ℂ →L[ℝ] ℝ × (Fin X.N → ℝ))
  have rd : ∀ {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V'] {g : X.Srf.S → V'}, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V') ∞ g (φ.symm q.2.1) → ContDiffAt ℝ ∞ (fun x : Z => g (φ.symm x.2.1)) q := fun {V'} _ _ {g} hg =>
    ContDiffAt.comp (g := fun z : ℂ => g (φ.symm z)) (f := fun x : Z => x.2.1) q (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := g) q.2.1 hg (hφ.smooth_symm _ hq))) contDiffAt_snd.fst
  have a1 : ContDiffAt ℝ ∞ (fun x : Z => (x.1.2, x.2.1)) q := contDiffAt_fst.snd.prodMk contDiffAt_snd.fst
  have a2 : ContDiffAt ℝ ∞ (fun x : Z => Φ (x.1.2, x.2.1)) q := ContDiffAt.comp (g := Φ) q hΦ a1
  have a3 : ContDiffAt ℝ ∞ (fun x : Z => (x.2.1, Φ (x.1.2, x.2.1) + x.2.2.1)) q := contDiffAt_snd.fst.prodMk (a2.add contDiffAt_snd.snd.fst)
  have hm := contDiffAt_mCh (C := C) hφ (x := (q.2.1, Φ (q.1.2, q.2.1) + q.2.2.1)) hq hp
  have a4 : ContDiffAt ℝ ∞ (fun x : Z => mCh C φ (x.2.1, Φ (x.1.2, x.2.1) + x.2.2.1)) q := ContDiffAt.comp (g := mCh C φ) q hm a3
  have a5 : ContDiffAt ℝ ∞ (fun x : Z => fderiv ℝ (mCh C φ) (x.2.1, Φ (x.1.2, x.2.1) + x.2.2.1)) q := ContDiffAt.comp (g := fderiv ℝ (mCh C φ)) q (hm.fderiv_right (m := ∞) (by simp)) a3
  have a6 : ContDiffAt ℝ ∞ (fun x : Z => fderiv ℝ Φ (x.1.2, x.2.1)) q := ContDiffAt.comp (g := fderiv ℝ Φ) q (hΦ.fderiv_right (m := ∞) (by simp)) a1
  have a7 : ContDiffAt ℝ ∞ (fun x : Z => (fderiv ℝ Φ (x.1.2, x.2.1)).comp (ContinuousLinearMap.inr ℝ M₁ ℂ) + x.2.2.2) q := (a6.clm_comp contDiffAt_const).add contDiffAt_snd.snd.snd
  -- the derivative on a vector
  have a8 : ∀ {c : Z → ℂ}, ContDiffAt ℝ ∞ c q → ContDiffAt ℝ ∞ (fun x : Z => dCh C φ Φ x.1.2 x.2.1 x.2.2.1 x.2.2.2 (c x)) q := fun {c} hc =>
    a5.clm_apply (hc.prodMk (a7.clm_apply hc))
  have b1 : ContDiffAt ℝ ∞ (fun x : Z => (-2 * Real.pi * x.2.1 : ℂ)) q := contDiffAt_const.mul contDiffAt_snd.fst
  have b2 : ContDiffAt ℝ ∞ (fun x : Z => rInv X φ (x.1.1, x.2.1)) q := ContDiffAt.comp (g := rInv X φ) q hr (contDiffAt_fst.fst.prodMk contDiffAt_snd.fst)
  have b3 := b2.clm_apply b1
  have b4 : ContDiffAt ℝ ∞ (fun x : Z => 2 * (Complex.I * (-2 * Real.pi * x.2.1)) - Complex.I * rInv X φ (x.1.1, x.2.1) (-2 * Real.pi * x.2.1)) q := (contDiffAt_const.mul (contDiffAt_const.mul b1)).sub (contDiffAt_const.mul b3)
  have c1 : ContDiffAt ℝ ∞ (fun x : Z => 𝒜.aK (mCh C φ (x.2.1, Φ (x.1.2, x.2.1) + x.2.2.1)).2) q := 𝒜.contDiff_aK.contDiffAt.comp q a4.snd
  have c2 : ContDiffAt ℝ ∞ (fun x : Z => T ((mCh C φ (x.2.1, Φ (x.1.2, x.2.1) + x.2.2.1)).2, emC X.L (X.B.u (φ.symm x.2.1)), χ (φ.symm x.2.1))) q :=
    hT.contDiffAt.comp q (a4.snd.prodMk ((rd ((h.coeff 𝒜 (contDiff_id (E := Fin X.N → ℝ))).smooth _ hp)).prodMk (rd hχ)))
  have c3 : ContDiffAt ℝ ∞ (fun _ : Z => (1 / 2 : ℝ)) q := contDiffAt_const
  exact c2.clm_apply (c3.smul ((a8 b3).add (c1.clm_apply (a8 b4))))

end Coef

end SFT.Filler
