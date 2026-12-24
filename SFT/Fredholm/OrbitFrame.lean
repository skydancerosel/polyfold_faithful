import SFT.AsymptoticOperator
import SFT.Orbit.CauchyRiemannOrbit
import SFT.Orbit.CauchyRiemannGluedLin
import SFT.Fredholm.OrbitModel

/-!
# The frame of the symplectization along a periodic orbit

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §18.3.1, Lemma 18.14, Definition 18.15, formula (39).

Let `φ` be special coordinates (Definition 18.12) with values in `S¹ × F`, `γ = φ.loop`, `dγ/dt = τ R(γ)`, and let `Φ : Q → ℝ^ι` be smooth near `γ` with injective
tangent maps (`OrbitChart`; `Φ` is a proper embedding of `Q`, or an embedding of a tube around `γ`).  Put `ψ = Φ ∘ φ⁻¹`, a map near `ℝ × {0} ⊂ ℝ × F`.

* `OrbitChart.frame u : ℂ ⊕ F → ℝ × ℝ^ι`, `(z, Δ) ↦ (Re z, Dψ(u, 0)(Im z / τ, Δ))`: it is `T(id × Φ)` applied to `(Re z) ∂_a + (Im z) R + Tφ⁻¹(0, Δ)`.
* **`frameQ_J`**: `J̃` corresponds to `i ⊕ J₀`; **`frameQ_metric`**: the frame is isometric for the metric
  `a a' + λ(v) λ(v') + ω(v, J v')` of `ℝ × TQ`.
* **`fderiv_J_frame`**: for every extension `𝐉` of `J̃`,
  `(D𝐉(γ̂) Dψ ŷ)(0, γ̂') = -𝐉(γ̂)(0, D²ψ(ŷ, (1, 0)) + Dψ(0, B Δ))`, `ŷ = (h, Δ)`; it is the derivative of the equation
  `𝐉(ψ(y))(0, Dψ(y) X(y)) = (-τ, 0)`, where `X = τ Tφ ∘ R ∘ φ⁻¹`, and `B` is the loop of Lemma 18.14.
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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : ComplexStr F}
  {ι : Type} [Fintype ι]

/-- **A map `Φ : Q → ℝ^ι`, smooth near the loop `γ`, with injective tangent maps along `γ`**, defined on an open set `U ⊃ γ(S¹)`. -/
structure OrbitChart (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]
    (γ : S¹ → Q) (ι : Type) [Fintype ι] where
  /-- the map -/
  Φ : Q → ι → ℝ
  /-- the open set -/
  U : Set Q
  isOpen : IsOpen U
  mem : ∀ t, γ t ∈ U
  smooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) ∞ Φ U
  inj : ∀ t, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) Φ (γ t))

/-- A proper embedding of `Q` gives such a map. -/
def _root_.SFT.IsProperEmbedding.orbitChart {Φ : Q → ι → ℝ} (h : IsProperEmbedding E Φ) (γ : S¹ → Q) : OrbitChart E γ ι where
  Φ := Φ
  U := univ
  isOpen := isOpen_univ
  mem _ := mem_univ _
  smooth := h.contMDiff.contMDiffOn
  inj t := h.injective_mfderiv (γ t)

/-- The endomorphism `𝐉` of `ℝ × ℝ^ι`, depending on the point of `ℝ^ι`, **extends `J̃`** near `γ`. -/
def OrbitChart.Extends {γ : S¹ → Q} (c : OrbitChart E γ ι) (J : H.CompatibleJ) (A : (ι → ℝ) → Tgt ι →L[ℝ] Tgt ι) : Prop :=
  ∀ q ∈ c.U, ∀ (a : ℝ) (v : E), A (c.Φ q) (a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) c.Φ q v) =
    ((J.Jtilde q (a, v)).1, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) c.Φ q (J.Jtilde q (a, v)).2)

/-! ## 1. The frame of `ℝ × TQ` -/

section Intrinsic

variable (φ : SpecialCoord J J₀) (τ : ℝ)

/-- `(z, Δ) ↦ (Im z / τ, Δ)`. -/
def modR (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (τ : ℝ) : SumV F →L[ℝ] ℝ × F :=
  ((τ⁻¹ • Complex.imCLM).prodMap (ContinuousLinearMap.id ℝ F)).comp (sumE F : SumV F →L[ℝ] ℂ × F)

theorem modR_apply (v : SumV F) : modR F τ v = (τ⁻¹ * (sumE F v).1.im, (sumE F v).2) := rfl

/-- **The frame of `ℝ × T_{γ(u)}Q`**: `(z, Δ) ↦ (Re z, (Im z) R + Tφ⁻¹(0, Δ))`. -/
def frameQ (u : ℝ) (v : SumV F) : ℝ × E := ((sumE F v).1.re, φ.D (u, 0) (modR F τ v))

variable {φ τ}

theorem frameQ_eq (hγ : SolvesReeb H φ.loop τ) (hτ : τ ≠ 0) (u : ℝ) (v : SumV F) :
    frameQ φ τ u v = ((sumE F v).1.re, (sumE F v).1.im • H.reeb (φ.loop u) + φ.D (u, 0) (0, (sumE F v).2)) := by
  rw [frameQ, modR_apply, SpecialCoord.D_apply hγ]
  congr 3; field_simp

/-- **`J̃` in the frame is `i ⊕ J₀`.** -/
theorem frameQ_J (hγ : SolvesReeb H φ.loop τ) (hτ : τ ≠ 0) (u : ℝ) (v : SumV F) :
    J.Jtilde (φ.loop u) (frameQ φ τ u v) = frameQ φ τ u ((sumCS J₀).J v) := by
  have h1 : sumE F ((sumCS J₀).J v) = (iStr.J (sumE F v).1, J₀.J (sumE F v).2) := sumE_sumMap _ _ _
  have h2 : iStr.J (sumE F v).1 = Complex.I * (sumE F v).1 := rfl
  have hx : φ.D (u, 0) (0, (sumE F v).2) ∈ H.xi (φ.loop u) := φ.xi u _
  rw [frameQ_eq hγ hτ, frameQ_eq hγ hτ, J.Jtilde_eq _ _ _ hx, h1, h2]
  have h3 : J.J (φ.loop u) (φ.D (u, 0) (0, (sumE F v).2)) = φ.D (u, 0) (0, J₀.J (sumE F v).2) := φ.complex u _
  rw [h3]; simp

/-- **The frame is isometric** for the metric `a a' + λ(v) λ(v') + ω(v, J v')` of `ℝ × TQ`. -/
theorem frameQ_metric (hγ : SolvesReeb H φ.loop τ) (hτ : τ ≠ 0) (u : ℝ) (v w : SumV F) :
    (frameQ φ τ u v).1 * (frameQ φ τ u w).1 + H.lam (φ.loop u) ![(frameQ φ τ u v).2] * H.lam (φ.loop u) ![(frameQ φ τ u w).2] +
      H.om (φ.loop u) ![(frameQ φ τ u v).2, J.J (φ.loop u) (frameQ φ τ u w).2] = ⟪v, w⟫ := by
  have h1 : ∀ (r : ℝ) (Δ : F), H.lam (φ.loop u) ![r • H.reeb (φ.loop u) + φ.D (u, 0) (0, Δ)] = r := fun r Δ => by
    have hx : φ.D (u, 0) (0, Δ) ∈ H.xi (φ.loop u) := φ.xi u Δ
    rw [H.lam_add, H.lam_smul, H.lam_reeb, H.mem_xi.1 hx, mul_one, add_zero]
  have h2 : ∀ (r r' : ℝ) (Δ Δ' : F), H.om (φ.loop u) ![r • H.reeb (φ.loop u) + φ.D (u, 0) (0, Δ),
      J.J (φ.loop u) (r' • H.reeb (φ.loop u) + φ.D (u, 0) (0, Δ'))] = ⟪Δ, Δ'⟫ := fun r r' Δ Δ' => by
    rw [map_add, map_smul, J.reeb, smul_zero, zero_add, ← twoL_apply, map_add, map_smul, _root_.add_apply, _root_.smul_apply,
      twoL_apply, twoL_apply, H.om_reeb, smul_zero, zero_add]
    exact φ.isom u Δ Δ'
  rw [frameQ_eq hγ hτ, frameQ_eq hγ hτ, h1, h1, h2, inner_sumV, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

end Intrinsic

/-! ## 2. The frame in `ℝ × ℝ^ι` -/

namespace OrbitChart

variable {φ : SpecialCoord J J₀} (c : OrbitChart E φ.loop ι)

/-- `ψ = Φ ∘ φ⁻¹` on `ℝ × F`. -/
def psi (y : ℝ × F) : ι → ℝ := c.Φ (φ.lift y)

/-- The domain of `ψ`. -/
def dom : Set (ℝ × F) := φ.dom ∩ φ.lift ⁻¹' c.U

theorem dom_mem {y : ℝ × F} (hy : y ∈ c.dom) : c.dom ∈ 𝓝 y :=
  inter_mem (φ.isOpen_dom.mem_nhds hy.1) ((φ.lift_smooth hy.1).continuousAt.preimage_mem_nhds (c.isOpen.mem_nhds hy.2))

theorem axis_mem (u : ℝ) : (u, (0 : F)) ∈ c.dom := ⟨φ.axis_mem u, c.mem u⟩

theorem contDiffAt_psi {y : ℝ × F} (hy : y ∈ c.dom) : ContDiffAt ℝ ∞ c.psi y :=
  (((c.smooth.contMDiffAt (c.isOpen.mem_nhds hy.2)).comp y (φ.lift_smooth hy.1))).contDiffAt

theorem fderiv_psi {y : ℝ × F} (hy : y ∈ c.dom) (v : ℝ × F) :
    fderiv ℝ c.psi y v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) c.Φ (φ.lift y) (φ.D y v) := by
  have h1 := ((c.smooth.contMDiffAt (c.isOpen.mem_nhds hy.2)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := h1.comp y (φ.hasMFDerivAt hy.1)
  have h3 : HasFDerivAt c.psi ((show E →L[ℝ] ι → ℝ from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) c.Φ (φ.lift y)).comp (φ.D y)) y := h2.hasFDerivAt
  rw [h3.fderiv]; rfl

theorem psi_axis (u : ℝ) : c.psi (u, 0) = c.Φ (φ.loop u) := rfl

/-- `ψ` is `1`-periodic. -/
theorem psi_add_one (y : ℝ × F) : c.psi (y + (1, 0)) = c.psi y := by rw [psi, φ.lift_add_one]; rfl

theorem fderiv_psi_add_one (u : ℝ) : fderiv ℝ c.psi (u + 1, 0) = fderiv ℝ c.psi (u, 0) := by
  have h1 : (fun y => c.psi (y + (1, 0))) = c.psi := funext c.psi_add_one
  have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := c.psi) (x := (u, (0 : F))) (1, 0)
  have h3 : (u, (0 : F)) + (1, 0) = (u + 1, 0) := Prod.ext rfl (add_zero _)
  rw [h1, h3] at h2
  exact h2.symm

theorem contDiff_dpsi : ContDiff ℝ ∞ fun u : ℝ => fderiv ℝ c.psi (u, 0) := contDiff_iff_contDiffAt.2 fun u =>
  ContDiffAt.comp (g := fderiv ℝ c.psi) (f := fun u : ℝ => (u, (0 : F))) u ((c.contDiffAt_psi (c.axis_mem u)).fderiv_right (by simp))
    (contDiff_id.prodMk contDiff_const).contDiffAt

/-- The second derivative along the axis. -/
theorem hasDerivAt_dpsi (u : ℝ) : HasDerivAt (fun u : ℝ => fderiv ℝ c.psi (u, 0)) (fderiv ℝ (fderiv ℝ c.psi) (u, 0) (1, 0)) u := by
  have h1 : HasFDerivAt (fderiv ℝ c.psi) (fderiv ℝ (fderiv ℝ c.psi) (u, 0)) (u, 0) :=
    (((c.contDiffAt_psi (c.axis_mem u)).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  exact h1.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u (0 : F)))

/-- `γ̂' = Dψ(u, 0)(1, 0)`. -/
theorem hasDerivAt_loop (u : ℝ) : HasDerivAt (fun u : ℝ => c.Φ (φ.loop u)) (fderiv ℝ c.psi (u, 0) (1, 0)) u := by
  have h1 := ((c.contDiffAt_psi (c.axis_mem u)).differentiableAt (by simp)).hasFDerivAt
  exact h1.comp_hasDerivAt u ((hasDerivAt_id u).prodMk (hasDerivAt_const u (0 : F)))

theorem injective_dpsi (u : ℝ) : Injective (fderiv ℝ c.psi (u, 0)) := fun v w h => by
  rw [c.fderiv_psi (c.axis_mem u), c.fderiv_psi (c.axis_mem u)] at h
  exact (φ.bij _ (φ.axis_mem u)).1 (c.inj u h)

/-- **The frame** `(z, Δ) ↦ (Re z, Dψ(u, 0)(Im z / τ, Δ))`. -/
def frame (τ u : ℝ) : SumV F →L[ℝ] Tgt ι :=
  (Complex.reCLM.comp ((ContinuousLinearMap.fst ℝ ℂ F).comp (sumE F : SumV F →L[ℝ] ℂ × F))).prod ((fderiv ℝ c.psi (u, 0)).comp (modR F τ))

theorem frame_apply (τ u : ℝ) (v : SumV F) : c.frame τ u v = ((sumE F v).1.re, fderiv ℝ c.psi (u, 0) (modR F τ v)) := rfl

/-- The frame is `T(id × Φ)` applied to the frame of `ℝ × TQ`. -/
theorem frame_eq (τ u : ℝ) (v : SumV F) : c.frame τ u v =
    ((frameQ φ τ u v).1, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) c.Φ (φ.loop u) (frameQ φ τ u v).2) := by
  rw [frame_apply, c.fderiv_psi (c.axis_mem u)]; rfl

theorem injective_frame {τ : ℝ} (hτ : τ ≠ 0) (u : ℝ) : Injective (c.frame τ u) := fun v w h => by
  rw [frame_apply, frame_apply] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h3 := c.injective_dpsi u h2
  rw [modR_apply, modR_apply] at h3
  obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h3
  exact sumV_ext (Complex.ext h1 (mul_left_cancel₀ (inv_ne_zero hτ) h4)) h5

variable {c} {A : (ι → ℝ) → Tgt ι →L[ℝ] Tgt ι} {τ : ℝ}

/-- **`𝐉` in the frame is `i ⊕ J₀`.** -/
theorem Extends.frame (hA : c.Extends J A) (hγ : SolvesReeb H φ.loop τ) (hτ : τ ≠ 0) (u : ℝ) (v : SumV F) :
    A (c.Φ (φ.loop u)) (c.frame τ u v) = c.frame τ u ((sumCS J₀).J v) := by
  rw [frame_eq, frame_eq, ← frameQ_J hγ hτ]
  exact hA _ (c.mem u) _ _

/-- `𝐉(ψ(y))(0, Dψ(y) X(y)) = (-τ, 0)` near the axis. -/
theorem Extends.apply_field (hA : c.Extends J A) {y : ℝ × F} (hy : y ∈ c.dom) :
    A (c.psi y) (0, fderiv ℝ c.psi y (φ.field τ y)) = (-τ, 0) := by
  rw [c.fderiv_psi hy, φ.D_field τ hy.1]
  refine (hA _ hy.2 0 _).trans ?_
  have h : J.Jtilde (φ.lift y) (0, τ • H.reeb (φ.lift y)) = (-τ, 0) := by
    have := J.Jtilde_eq (φ.lift y) 0 τ (Δ := 0) (Submodule.zero_mem _)
    rw [add_zero, zero_smul, map_zero, add_zero] at this; exact this
  rw [h]; exact Prod.ext rfl (map_zero _)

/-- **The derivative of `𝐉` along the orbit.** -/
theorem Extends.fderiv_J_frame (hA : c.Extends J A) (hs : ∀ u : ℝ, DifferentiableAt ℝ A (c.Φ (φ.loop u))) (hγ : SolvesReeb H φ.loop τ) (hτ : τ ≠ 0)
    (u h : ℝ) (Δ : F) : fderiv ℝ A (c.Φ (φ.loop u)) (fderiv ℝ c.psi (u, 0) (h, Δ)) (0, fderiv ℝ c.psi (u, 0) (1, 0)) =
      -A (c.Φ (φ.loop u)) (0, fderiv ℝ (fderiv ℝ c.psi) (u, 0) (1, 0) (h, Δ) + fderiv ℝ c.psi (u, 0) (0, φ.B τ (u : S¹) Δ)) := by
  have hy := c.axis_mem u
  have hψ := c.contDiffAt_psi hy
  have d1 : HasFDerivAt c.psi (fderiv ℝ c.psi (u, 0)) (u, 0) := (hψ.differentiableAt (by simp)).hasFDerivAt
  have d2 : HasFDerivAt (fderiv ℝ c.psi) (fderiv ℝ (fderiv ℝ c.psi) (u, 0)) (u, 0) :=
    ((hψ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have d3 := φ.hasFDerivAt_field τ u
  have d4 : HasFDerivAt (fun y => A (c.psi y)) _ (u, 0) := (hs u).hasFDerivAt.comp (u, (0 : F)) d1
  have d5 := (hasFDerivAt_const (0 : ℝ) (u, (0 : F))).prodMk (d2.clm_apply d3)
  have d6 := d4.clm_apply d5
  have d7 : (fun y => A (c.psi y) (0, fderiv ℝ c.psi y (φ.field τ y))) =ᶠ[𝓝 (u, 0)] fun _ => (-τ, 0) := by
    filter_upwards [c.dom_mem hy] with y hy' using hA.apply_field hy'
  have d8 := d6.unique ((hasFDerivAt_const ((-τ, 0) : Tgt ι) (u, (0 : F))).congr_of_eventuallyEq d7)
  have d9 := congrArg (fun L : ℝ × F →L[ℝ] Tgt ι => L (h, Δ)) d8
  have hsym : fderiv ℝ (fderiv ℝ c.psi) (u, 0) (h, Δ) (1, 0) = fderiv ℝ (fderiv ℝ c.psi) (u, 0) (1, 0) (h, Δ) :=
    (hψ.isSymmSndFDerivAt (by simpa using (WithTop.coe_le_coe.2 le_top : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ∞))).eq _ _
  have e1 : A (c.psi (u, 0)) (0, fderiv ℝ c.psi (u, 0) (φ.Bhat τ u (h, Δ)) + fderiv ℝ (fderiv ℝ c.psi) (u, 0) (h, Δ) (φ.field τ (u, 0))) +
      fderiv ℝ A (c.psi (u, 0)) (fderiv ℝ c.psi (u, 0) (h, Δ)) (0, fderiv ℝ c.psi (u, 0) (φ.field τ (u, 0))) = 0 := d9
  rw [SpecialCoord.field_axis hγ, SpecialCoord.Bhat_apply hγ hτ, hsym, c.psi_axis, add_comm (fderiv ℝ c.psi (u, 0) _)] at e1
  exact eq_neg_of_add_eq_zero_right e1

end OrbitChart

end SFT.Fredholm
