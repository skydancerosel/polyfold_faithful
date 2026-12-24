import SFT.Building.EndModels
import SFT.Building.EndSections
import SFT.Fredholm.LocalParametrix
import GWMemoir.General.SobolevMultipliers

/-!
# The Cauchy–Riemann operator in a frame, in polar coordinates

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §6.3, §11; HWZ, *Applications of Polyfold Theory I*, §4.4.

A holomorphic chart `φ` about a point `x` of the surface is read in the coordinates `φ = e^{-2π(s+it)}`. Over an open set `U` of the chart the bundle `V` has a
frame `Λ(y) : V₀ ≅ V_y`, complex linear, in which `2 (∂̄ + A)(∂_s)` is `∂_s + J₀ ∂_t + S(t) + N`. If `x` is a point with a weight, `N` is of all
classes of the system at `x`, `S(t)` is a loop of symmetric maps, and `-J₀ ∂_t - S` has no eigenvalue in `(-w_m(x), 0)`. If `x` is not a point with a
weight then `x ∉ U`, and `N` is only smooth: such a frame describes the operator near a point next to `x`.

* **`Frame`**: these data. `Frame.zo`: the term of order zero in the frame.
* **`Frame.cr_frame`**: the operator in the frame. `Frame.smooth_zo`: the term of order zero is smooth.
* `exists_read`: functions on the surface with support in a closed set of `U`, read on the cylinder; `Frame.push_mem`, `Frame.form_mem`: the way back.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (IsSymm IsLoopSmooth)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The term of order zero of `2 (∂̄ + A)(∂_s)` in the frame `Λ`, with the inverse `Λ'`. -/
def zoOf (B : W.EndBundle F) (A : X.S → F →L[ℝ] E2 →L[ℝ] F) (φ : OpenPartialHomeomorph X.S ℂ) (Λ : X.S → V →L[ℝ] F) (Λ' : X.S → F →L[ℝ] V) (y : X.S) :
    V →L[ℝ] V :=
  Λ' y ∘L (B.P y ∘L X.d Λ y (X.ds φ y) + B.K y ∘L X.d Λ y (X.j.J y (X.ds φ y)) +
    (2 : ℝ) • (ContinuousLinearMap.apply ℝ F (X.ds φ y) ∘L A y) ∘L Λ y)

variable (V) in
/-- **A frame of the bundle in polar coordinates**, in which the operator has the asymptotic form `∂_s + J₀ ∂_t + S(t)`. -/
structure Frame (B : W.EndBundle F) (A : X.S → F →L[ℝ] E2 →L[ℝ] F) where
  φ : OpenPartialHomeomorph X.S ℂ
  x : X.S
  hφ : X.IsHolChart φ x
  U : Set X.S
  isOpen : IsOpen U
  sub : U ⊆ φ.source
  pt : ∀ y ∈ U, y ∈ W.pts → y = x
  off : x ∈ W.pts ∨ x ∉ U
  J₀ : ComplexStr V
  S : C(S¹, V →L[ℝ] V)
  symm : IsSymm S
  smooth_S : IsLoopSmooth S
  gap : ∀ m, ∀ μ ∈ specSet (SFT.Fredholm.asymOp J₀ S), μ ∉ Ioo (-W.w m x) 0
  Λ : X.S → V →L[ℝ] F
  Λ' : X.S → F →L[ℝ] V
  smooth : ∀ y ∈ U, y ∉ W.pts → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V →L[ℝ] F) ∞ Λ y
  smooth' : ∀ y ∈ U, y ∉ W.pts → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] V) ∞ Λ' y
  bdd : x ∈ W.pts → BddEnd fun p => Λ (X.polar φ p)
  bdd' : x ∈ W.pts → BddEnd fun p => Λ' (X.polar φ p)
  inv : ∀ y ∈ U, y ∉ W.pts → ∀ v, Λ' y (Λ y v) = v
  proj : ∀ y ∈ U, y ∉ W.pts → ∀ v, Λ y (Λ' y v) = B.P y v
  cplx : ∀ y ∈ U, y ∉ W.pts → ∀ v, B.K y (Λ y v) = Λ y (J₀.J v)
  /-- the asymptotic form of the operator -/
  rest : x ∈ W.pts → ∀ k m, P1WiEnd k (W.w m x) fun p => zoOf B A φ Λ Λ' (X.polar φ p) - S (p.2 : S¹)

/-! ## 1. Functions on the surface, read on the cylinder -/

section Read

variable {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S}

/-- The points of the cylinder which are mapped into `C`. -/
def cyl (X : NodedSurface) (φ : OpenPartialHomeomorph X.S ℂ) (C : Set X.S) : Set (ℝ × ℝ) := {p | expPolar p ∈ φ.target ∧ X.polar φ p ∈ C}

lemma mem_cyl {C : Set X.S} {p : ℝ × ℝ} : p ∈ cyl X φ C ↔ expPolar p ∈ φ.target ∧ X.polar φ p ∈ C := Iff.rfl

lemma cyl_eq {C : Set X.S} (hC : C ⊆ φ.source) : cyl X φ C = expPolar ⁻¹' (φ '' C) := by
  ext p
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨_, h2, φ.right_inv h1⟩
  · rintro ⟨y, hy, h⟩
    refine ⟨h ▸ φ.map_source (hC hy), ?_⟩
    rw [NodedSurface.polar, ← h, φ.left_inv (hC hy)]; exact hy

lemma isCompact_image {C : Set X.S} (hC : IsClosed C) (hs : C ⊆ φ.source) : IsCompact (φ '' C) :=
  hC.isCompact.image_of_continuousOn (φ.continuousOn.mono hs)

lemma isClosed_cyl {C : Set X.S} (hC : IsClosed C) (hs : C ⊆ φ.source) : IsClosed (cyl X φ C) := by
  rw [cyl_eq hs]; exact (isCompact_image hC hs).isClosed.preimage continuous_expPolar

lemma cyl_bdd {C : Set X.S} (hC : IsClosed C) (hs : C ⊆ φ.source) : ∃ a : ℝ, ∀ p ∈ cyl X φ C, a < p.1 := by
  obtain ⟨R, hR⟩ := (isCompact_image (φ := φ) hC hs).isBounded.exists_norm_le
  refine ⟨-Real.log (max R 0 + 1) / (2 * Real.pi) , fun p hp => ?_⟩
  rw [cyl_eq hs] at hp
  have h1 := hR _ hp
  rw [GWMemoir.norm_expPolar] at h1
  have h2 : Real.exp (-2 * Real.pi * p.1) < max R 0 + 1 := lt_of_le_of_lt (h1.trans (le_max_left R 0)) (lt_add_one _)
  have h3 := (Real.lt_log_iff_exp_lt (by positivity)).2 h2
  rw [div_lt_iff₀ (by positivity)]
  linarith

lemma cyl_add_one {C : Set X.S} {s t : ℝ} : (s, t + 1) ∈ cyl X φ C ↔ (s, t) ∈ cyl X φ C := by
  rw [mem_cyl, mem_cyl, expPolar_add_one, NodedSurface.polar_add_one]

/-- **Functions on the cylinder with support in a closed subset of the chart** are elements of `H^{k,d}`. -/
theorem exists_read {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) {C : Set X.S} (hC : IsClosed C) (hs : C ⊆ φ.source) {g : ℝ × ℝ → V}
    (hper : ∀ s t, g (s, t + 1) = g (s, t)) (h0 : ∀ p ∉ cyl X φ C, g p = 0) (hg : ∀ p ∈ cyl X φ C, SobInvAt saGL k g p) (he : P1WiEnd k d g) :
    ∃ u : Mdl.Sp V k hd, ∀ p, Mdl.val hk u p = g p := by
  obtain ⟨a, ha⟩ := cyl_bdd hC hs
  refine Mdl.exists_val hk hper (fun p => ?_) (a := a) (fun p hp => h0 p fun h => (ha p h).not_ge hp) he
  by_cases hp : p ∈ cyl X φ C
  · exact hg p hp
  · refine (sobInvAt_const saGL (0 : V) p).congr ?_
    filter_upwards [(isClosed_cyl hC hs).isOpen_compl.mem_nhds hp] with q hq using (h0 q hq).symm

lemma end_zero {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {d : ℝ} (hd : 0 ≤ d) : P1WiEnd k d fun _ : ℝ × ℝ => (0 : E) := by
  have := EndClass.const (F := E) (k := k) hd 0
  rw [EndClass] at this
  simpa using this

/-- Near the end there are no points of a closed set which does not contain `x`. -/
lemma eventually_notMem_cyl (hφ : X.IsHolChart φ x) {C : Set X.S} (hC : IsClosed C) (hx : x ∉ C) : ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → p ∉ cyl X φ C := by
  obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (hC.isOpen_compl.mem_nhds hx)
  exact ⟨s, fun p hp h => (hs p hp).2 h.2⟩

end Read

/-! ## 2. The operator in the frame -/

namespace Frame

variable {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} (Φ : B.Frame V A) {y : X.S}

/-- The term of order zero in the frame. -/
def zo (y : X.S) : V →L[ℝ] V := zoOf B A Φ.φ Φ.Λ Φ.Λ' y

lemma ne_zero (hy : y ∈ Φ.U) (hW : y ∉ W.pts) : Φ.φ y ≠ 0 := fun h => by
  have h1 : y = Φ.x := Φ.φ.injOn (Φ.sub hy) Φ.hφ.1 (h.trans Φ.hφ.2.1.symm)
  rcases Φ.off with h2 | h2
  · exact hW (h1 ▸ h2)
  · exact h2 (h1 ▸ hy)

lemma polar_notMem {p : ℝ × ℝ} (hp : p ∈ cyl X Φ.φ Φ.U) : X.polar Φ.φ p ∉ W.pts := fun h => by
  have h1 := Φ.pt _ hp.2 h
  have h2 : Φ.φ (X.polar Φ.φ p) = 0 := by rw [h1]; exact Φ.hφ.2.1
  rw [NodedSurface.polar, Φ.φ.right_inv hp.1] at h2
  exact expPolar_ne_zero p h2

lemma proj_frame (hy : y ∈ Φ.U) (hW : y ∉ W.pts) (v : V) : B.P y (Φ.Λ y v) = Φ.Λ y v := by rw [← Φ.proj y hy hW, Φ.inv y hy hW]

/-- `∂_s` and `∂_t` of a map read in polar coordinates. -/
lemma fderiv_polar {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {h : X.S → E} {p : ℝ × ℝ} (hp : p ∈ cyl X Φ.φ Φ.U)
    (hh : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) h (X.polar Φ.φ p)) :
    fderiv ℝ (fun q => h (X.polar Φ.φ q)) p (1, 0) = X.d h (X.polar Φ.φ p) (X.ds Φ.φ (X.polar Φ.φ p)) ∧
      fderiv ℝ (fun q => h (X.polar Φ.φ q)) p (0, 1) = X.d h (X.polar Φ.φ p) (X.j.J (X.polar Φ.φ p) (X.ds Φ.φ (X.polar Φ.φ p))) := by
  have h1 : Φ.φ (X.polar Φ.φ p) = expPolar p := Φ.φ.right_inv hp.1
  have h2 := (NodedSurface.d_polar (f := h) Φ.hφ hp.1 hh).fderiv
  rw [h2, NodedSurface.ds, Φ.hφ.J_vec (Φ.sub hp.2), h1]
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, areaPLin_apply]
  constructor <;> congr 2 <;> simp <;> ring

/-- **The operator in the frame**: if `h = Λ v`, then `2 Λ' (∂̄h + A h)(∂_s) = ∂_s v + J₀ ∂_t v + Z v`. -/
theorem cr_frame {h : X.S → F} {v : ℝ × ℝ → V} {p : ℝ × ℝ} (hp : p ∈ cyl X Φ.φ Φ.U) (hh : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, F) h (X.polar Φ.φ p))
    (hv : DifferentiableAt ℝ v p) (e : ∀ᶠ q in 𝓝 p, h (X.polar Φ.φ q) = Φ.Λ (X.polar Φ.φ q) (v q)) :
    (2 : ℝ) • Φ.Λ' (X.polar Φ.φ p) (B.cr A h (X.polar Φ.φ p) (X.ds Φ.φ (X.polar Φ.φ p))) =
      fderiv ℝ v p (1, 0) + Φ.J₀.J (fderiv ℝ v p (0, 1)) + Φ.zo (X.polar Φ.φ p) (v p) := by
  set y := X.polar Φ.φ p with hy
  have hW : y ∉ W.pts := Φ.polar_notMem hp
  have hΛ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, V →L[ℝ] F) Φ.Λ y := (Φ.smooth y hp.2 hW).mdifferentiableAt (by simp)
  have d1 : DifferentiableAt ℝ (fun q => Φ.Λ (X.polar Φ.φ q)) p := (NodedSurface.d_polar Φ.hφ hp.1 hΛ).differentiableAt
  obtain ⟨a1, a2⟩ := Φ.fderiv_polar hp hh
  obtain ⟨b1, b2⟩ := Φ.fderiv_polar hp hΛ
  have key : ∀ w, fderiv ℝ (fun q => h (X.polar Φ.φ q)) p w = Φ.Λ y (fderiv ℝ v p w) + fderiv ℝ (fun q => Φ.Λ (X.polar Φ.φ q)) p w (v p) := fun w => by
    rw [EventuallyEq.fderiv_eq e, fderiv_clm_apply d1 hv]; rfl
  have k1 := key (1, 0)
  have k2 := key (0, 1)
  rw [a1, b1] at k1
  rw [a2, b2] at k2
  have k3 : h y = Φ.Λ y (v p) := e.self_of_nhds
  rw [cr_off A h hW, _root_.add_apply, dbar_apply B h hW, k1, k2, k3, map_add, map_smul, smul_add, smul_smul]
  norm_num
  rw [Φ.proj_frame hp.2 hW, Φ.cplx y hp.2 hW, Φ.inv y hp.2 hW, Φ.inv y hp.2 hW]
  simp only [zo, zoOf, ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply, map_add, map_smul, ContinuousLinearMap.apply_apply]
  abel

/-! ## 3. Smoothness of the coefficients -/

/-- The derivative of a map which is smooth near a point, on a coordinate vector field. -/
lemma smooth_d_vec' {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X.S → E} {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hφ : X.IsHolChart φ x)
    (hys : y ∈ φ.source) (hf : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ f z) {c : X.S → ℂ} (hc : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ c y) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ (fun z => X.d f z (X.vec φ z (c z))) y := by
  have h0 : ContDiffAt ℝ ∞ (fun w => f (φ.symm w)) (φ y) := contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (φ y) (g := f) (by
    rw [φ.left_inv hys]; exact hf.self_of_nhds) (hφ.smooth_symm _ (φ.map_source hys)))
  have h1 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ →L[ℝ] E) ∞ (fun z => fderiv ℝ (fun w => f (φ.symm w)) (φ z)) y :=
    (h0.fderiv_right (m := ∞) (by simp)).contMDiffAt.comp y (hφ.smooth y hys)
  refine (h1.clm_apply hc).congr_of_eventuallyEq ?_
  filter_upwards [φ.open_source.mem_nhds hys, hf] with z hz hz'
  rw [(hφ.d_vec hz (hz'.mdifferentiableAt (by simp))).fderiv]; rfl

/-- The coefficients `A(∂_s)`, for `A` a term of order zero. -/
lemma smooth_A (hA : B.IsZeroOrder A) {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (hφ : X.IsHolChart φ x) (hys : y ∈ φ.source) (hW : y ∉ W.pts) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] F) ∞ (fun z => ContinuousLinearMap.apply ℝ F (X.ds φ z) ∘L A z) y := by
  obtain ⟨φ', hφ', h1⟩ := hA.smooth y hW
  let q : X.S → ℂ := fun z => X.dφ φ' z (X.ds φ z)
  have hq : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) ∞ q y := hφ'.smooth_factor hφ hφ'.1 hys (smooth_ds hφ hys).self_of_nhds
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] F) ∞ (fun z => (q z).re • ContinuousLinearMap.id ℝ F - (q z).im • B.K z) y :=
    ((Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp y hq).smul contMDiffAt_const).sub
      ((Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp y hq).smul (B.K_coeff.smooth y hW))
  refine (h2.clm_comp h1.self_of_nhds).congr_of_eventuallyEq ?_
  filter_upwards [φ'.open_source.mem_nhds hφ'.1, EndSystem.eventually_notMem hW] with z hz hzW
  ext1 u
  change A z u (X.ds φ z) = _
  have h3 : X.ds φ z = X.vec φ' z (q z * 1) := by rw [mul_one, hφ'.vec_dφ hz]
  rw [h3, anti_mul (fun v => hA.anti z hzW u v) hφ' hz]; rfl

/-- **The term of order zero in the frame is smooth** off the points with weights. -/
theorem smooth_zo (hA : B.IsZeroOrder A) (hy : y ∈ Φ.U) (hW : y ∉ W.pts) : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V →L[ℝ] V) ∞ Φ.zo y := by
  have hn : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V →L[ℝ] F) ∞ Φ.Λ z := by
    filter_upwards [Φ.isOpen.mem_nhds hy, EndSystem.eventually_notMem hW] with z h1 h2 using Φ.smooth z h1 h2
  have hs := Φ.sub hy
  have h1 := smooth_d_vec' Φ.hφ hs hn (smooth_ds Φ.hφ hs).self_of_nhds
  have h2 : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, V →L[ℝ] F) ∞ (fun z => X.d Φ.Λ z (X.j.J z (X.ds Φ.φ z))) y := by
    refine (smooth_d_vec' Φ.hφ hs hn (c := fun z => Complex.I * (-2 * Real.pi * Φ.φ z))
      (((ContinuousLinearMap.mul ℝ ℂ Complex.I).contDiff.contMDiff.contMDiffAt).comp y (smooth_ds Φ.hφ hs).self_of_nhds)).congr_of_eventuallyEq ?_
    filter_upwards [Φ.φ.open_source.mem_nhds hs] with z hz
    rw [NodedSurface.ds, Φ.hφ.J_vec hz]
  exact (Φ.smooth' y hy hW).clm_comp ((((B.P_coeff.smooth y hW).clm_comp h1).add ((B.K_coeff.smooth y hW).clm_comp h2)).add
    ((contMDiffAt_const (I := 𝓘(ℝ, E2)) (I' := 𝓘(ℝ, ℝ)) (c := (2 : ℝ))).smul ((smooth_A hA Φ.hφ hs hW).clm_comp (Φ.smooth y hy hW))))

/-- Maps on the surface which are smooth near a point, read in polar coordinates. -/
lemma smooth_polar {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : X.S → E} {p : ℝ × ℝ} (hp : p ∈ cyl X Φ.φ Φ.U)
    (hf : ∀ y ∈ Φ.U, y ∉ W.pts → ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ f y) : ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ (fun q => f (X.polar Φ.φ q)) q := by
  have ho : IsOpen (cyl X Φ.φ Φ.U) := by
    rw [cyl_eq Φ.sub]; exact (Φ.φ.isOpen_image_of_subset_source Φ.isOpen Φ.sub).preimage continuous_expPolar
  filter_upwards [ho.mem_nhds hp] with q hq
  have h1 : ContDiffAt ℝ ∞ (fun z => f (Φ.φ.symm z)) (expPolar q) :=
    contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := f) (expPolar q) (hf _ hq.2 (Φ.polar_notMem hq)) (Φ.hφ.smooth_symm _ hq.1))
  exact h1.comp q (contDiff_expPolar.contDiffAt)

/-! ## 4. From the surface to the cylinder -/

variable (W) in
/-- **Cut-off functions** with support in `U`, constant near the points with weights. -/
structure _root_.SFT.EndSystem.Cut (U : Set X.S) where
  χ : X.S → ℝ
  smooth : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ
  supp : tsupport χ ⊆ U
  near : ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, χ y = χ x

/-- A function on the surface, read on the cylinder. -/
def rd (φ : OpenPartialHomeomorph X.S ℂ) (g : X.S → V) (p : ℝ × ℝ) : V := open Classical in if expPolar p ∈ φ.target then g (X.polar φ p) else 0

lemma rd_mem {g : X.S → V} {C : Set X.S} {p : ℝ × ℝ} (hp : p ∈ cyl X Φ.φ C) : rd Φ.φ g p = g (X.polar Φ.φ p) := if_pos hp.1

lemma rd_notMem {g : X.S → V} {C : Set X.S} (h0 : ∀ y ∉ C, g y = 0) {p : ℝ × ℝ} (hp : p ∉ cyl X Φ.φ C) : rd Φ.φ g p = 0 := by
  rw [rd]; split_ifs with h
  · exact h0 _ fun h' => hp ⟨h, h'⟩
  · rfl

lemma isOpen_cyl : IsOpen (cyl X Φ.φ Φ.U) := by
  rw [cyl_eq Φ.sub]; exact (Φ.φ.isOpen_image_of_subset_source Φ.isOpen Φ.sub).preimage continuous_expPolar

/-- For large `s` the points of the cylinder are mapped into a neighbourhood of `x`, off the points with weights. -/
lemma exists_ge {U : Set X.S} (hU : U ∈ 𝓝 Φ.x) : ∃ s : ℝ, ∀ p : ℝ × ℝ, s ≤ p.1 → expPolar p ∈ Φ.φ.target ∧ X.polar Φ.φ p ∈ U ∧ X.polar Φ.φ p ∉ W.pts := by
  obtain ⟨s, hs⟩ := Φ.hφ.exists_polar_nhds hU
  obtain ⟨s', hs'⟩ := Φ.hφ.exists_polar_mem (EndSystem.eventually_ne_notMem (W := W) Φ.x)
  exact ⟨max s s', fun p hp => ⟨(hs p ((le_max_left _ _).trans hp)).1, (hs p ((le_max_left _ _).trans hp)).2, (hs' p ((le_max_right _ _).trans hp)).2⟩⟩

lemma notMem_of_off (hx : Φ.x ∉ W.pts) {C : Set X.S} (hC : C ⊆ Φ.U) : Φ.x ∉ C := fun h => (Φ.off.resolve_left hx) (hC h)

/-- **Functions on the surface with support in a closed subset of `U`** give elements of `H^{k,d}(ℝ × S¹, V)`. -/
theorem exists_rd {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) {C : Set X.S} (hC : IsClosed C) (hCU : C ⊆ Φ.U) {g : X.S → V} (h0 : ∀ y ∉ C, g y = 0)
    (hg : ∀ y ∈ C, y ∉ W.pts → SobInvHloc k g y) (he : Φ.x ∈ W.pts → P1WiEnd k d fun p => g (X.polar Φ.φ p)) :
    ∃ u : Mdl.Sp V k hd, ∀ p, Mdl.val hk u p = rd Φ.φ g p := by
  refine exists_read hk hC (hCU.trans Φ.sub) (fun s t => ?_) (fun p hp => Φ.rd_notMem h0 hp) (fun p hp => ?_) ?_
  · unfold rd
    by_cases h : expPolar (s, t) ∈ Φ.φ.target
    · rw [if_pos h, if_pos (by rwa [expPolar_add_one]), NodedSurface.polar_add_one]
    · rw [if_neg h, if_neg (by rwa [expPolar_add_one])]
  · have hU : p ∈ cyl X Φ.φ Φ.U := ⟨hp.1, hCU hp.2⟩
    refine (NodedSurface.polar_of_hloc Φ.hφ hp.1 (hg _ hp.2 (Φ.polar_notMem hU))).congr ?_
    filter_upwards [Φ.isOpen_cyl.mem_nhds hU] with q hq using (Φ.rd_mem hq).symm
  · by_cases hx : Φ.x ∈ W.pts
    · obtain ⟨s, hs⟩ := Φ.exists_ge univ_mem
      exact (he hx).congr (s₁ := s) fun p hp => (if_pos (hs p hp).1).symm
    · obtain ⟨s, hs⟩ := eventually_notMem_cyl Φ.hφ hC (Φ.notMem_of_off hx hCU)
      exact (end_zero hd).congr (s₁ := s) fun p hp => (Φ.rd_notMem h0 (hs p hp)).symm

/-- **Coefficients on the cylinder** with support in a closed subset of `U`, which at the end are of all classes for the weight `d'`, act from
`H^{k,d}` to `H^{k,d'}`. -/
theorem exists_mul {k : ℕ} {d d' : ℝ} {hd : 0 ≤ d} {hd' : 0 ≤ d'} (hk : 3 ≤ k) {C : Set X.S} (hC : IsClosed C) (hCU : C ⊆ Φ.U) {n : ℝ × ℝ → V →L[ℝ] V}
    (hper : ∀ s t, n (s, t + 1) = n (s, t)) (h0 : ∀ p ∉ cyl X Φ.φ C, n p = 0) (hn : ∀ p ∈ cyl X Φ.φ C, ∀ᶠ q in 𝓝 p, ContDiffAt ℝ ∞ n q)
    (he : Φ.x ∈ W.pts → P1WiEnd k d' n) :
    ∃ Q : Mdl.Sp V k hd →L[ℝ] Mdl.Sp V k hd', ∀ u p, Mdl.val (show 2 ≤ k by omega) (Q u) p = n p (Mdl.val (show 2 ≤ k by omega) u p) := by
  have hk2 : 2 ≤ k := by omega
  refine exists_clm (fun p => n p ∘L Mdl.valL hk2 p) (fun p => Mdl.valL hk2 p) (fun u v h => Mdl.val_injective hk2 h) fun u => ?_
  refine exists_read (g := fun p => n p (Mdl.val hk2 u p)) hk2 hC (hCU.trans Φ.sub) (fun s t => by rw [hper, Mdl.val_per]) (fun p hp => by rw [h0 p hp]; rfl)
    (fun p hp => ?_) ?_
  · refine sobInvAt_mul (hn p hp) ?_
    refine (NodedSurface.polar_of_hloc Φ.hφ (f := fun y => Mdl.pval hk2 u (Φ.φ y)) hp.1 (NodedSurface.hloc_of_chart Φ.hφ (Φ.φ.map_target hp.1)
      (Mdl.sobInvAt_pval hk2 u (Φ.ne_zero (hCU hp.2) (Φ.polar_notMem ⟨hp.1, hCU hp.2⟩))))).congr ?_
    filter_upwards [Φ.isOpen_cyl.mem_nhds (show p ∈ cyl X Φ.φ Φ.U from ⟨hp.1, hCU hp.2⟩)] with q hq
    rw [NodedSurface.polar, Φ.φ.right_inv hq.1, Mdl.pval_expPolar]
  · by_cases hx : Φ.x ∈ W.pts
    · have h1 : EndClass k d (Mdl.val hk2 u) 0 := (Mdl.end_val hk2 u).congr (s₁ := 0) fun p _ => (sub_zero _).symm
      exact h1.bilin hk hk2 le_rfl (he hx) (ContinuousLinearMap.apply ℝ V)
    · obtain ⟨s, hs⟩ := eventually_notMem_cyl Φ.hφ hC (Φ.notMem_of_off hx hCU)
      exact (end_zero hd').congr (s₁ := s) fun p hp => by rw [h0 p (hs p hp)]; rfl

/-! ## 5. From the cylinder to the surface -/

variable {ℓ m : ℕ}

/-- `y ↦ χ(y) Λ(y) u(φ(y))`. -/
def push (χ : X.S → ℝ) {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) (u : Mdl.Sp V k hd) (y : X.S) : F := χ y • Φ.Λ y (Mdl.pval hk u (Φ.φ y))

lemma push_off (χ : W.Cut Φ.U) {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) (u : Mdl.Sp V k hd) {y : X.S} (hy : y ∉ tsupport χ.χ) : Φ.push χ.χ hk u y = 0 := by
  rw [push, image_eq_zero_of_notMem_tsupport hy, zero_smul]

lemma push_pt (χ : W.Cut Φ.U) {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) (u : Mdl.Sp V k hd) {y : X.S} (hy : y ∈ W.pts) : Φ.push χ.χ hk u y = 0 := by
  by_cases h : y ∈ tsupport χ.χ
  · rw [push, Φ.pt y (χ.supp h) hy, Φ.hφ.2.1, Mdl.pval_zero, map_zero, smul_zero]
  · exact Φ.push_off χ hk u h

lemma push_hloc (χ : W.Cut Φ.U) {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) (u : Mdl.Sp V k hd) (hy : y ∉ W.pts) : SobInvHloc k (Φ.push χ.χ hk u) y := by
  have : Nonempty X.S := ⟨y⟩
  by_cases h : y ∈ tsupport χ.χ
  · have hU := χ.supp h
    refine NodedSurface.hloc_smul (sobInvHloc_mul (X := X.conn) (M := Φ.Λ) ?_ (NodedSurface.hloc_of_chart Φ.hφ (Φ.sub hU)
      (Mdl.sobInvAt_pval hk u (Φ.ne_zero hU hy)))) (Eventually.of_forall fun z => χ.smooth z)
    filter_upwards [Φ.isOpen.mem_nhds hU, EndSystem.eventually_notMem hy] with z h1 h2 using Φ.smooth z h1 h2
  · refine NodedSurface.hloc_congr (NodedSurface.hloc_const (0 : F)) ?_
    filter_upwards [(isClosed_tsupport χ.χ).isOpen_compl.mem_nhds h] with z hz using (Φ.push_off χ hk u hz).symm

lemma push_end (χ : W.Cut Φ.U) {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) (u : Mdl.Sp V k hd) (hx : Φ.x ∈ W.pts) :
    P1WiEnd k d fun p => Φ.push χ.χ hk u (X.polar Φ.φ p) := by
  obtain ⟨s, hs⟩ := Φ.exists_ge (χ.near _ hx)
  refine (((Φ.bdd hx).mul_end (Mdl.end_val hk u)).clm (χ.χ Φ.x • ContinuousLinearMap.id ℝ F)).congr (s₁ := s) fun p hp => ?_
  have h1 : χ.χ (X.polar Φ.φ p) = χ.χ Φ.x := (hs p hp).2.1
  rw [push, h1, NodedSurface.polar, Φ.φ.right_inv (hs p hp).1, Mdl.pval_expPolar]; rfl

/-- **The way back to the sections.** -/
theorem push_mem (χ : W.Cut Φ.U) {hℓ : 2 ≤ ℓ} {hd : 0 ≤ W.w m Φ.x} (u : Mdl.Sp V (ℓ + m) hd) : Φ.push χ.χ (show 2 ≤ ℓ + m by omega) u ∈ B.secs ℓ hℓ m := by
  have hk : 2 ≤ ℓ + m := by omega
  have h1 : ∀ x ∈ W.pts, ∃ φ, X.IsHolChart φ x ∧ EndClass (ℓ + m) (W.w m x) (fun p => Φ.push χ.χ hk u (X.polar φ p)) (Φ.push χ.χ hk u x) := fun x hx => by
    by_cases hxx : x = Φ.x
    · subst hxx
      refine ⟨Φ.φ, Φ.hφ, (Φ.push_end χ hk u hx).congr (s₁ := 0) fun p _ => ?_⟩
      rw [Φ.push_pt χ hk u hx, sub_zero]
    · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
      have h2 : x ∉ tsupport χ.χ := fun h => hxx (Φ.pt x (χ.supp h) hx)
      obtain ⟨s, hs⟩ := hφ.exists_polar_nhds ((isClosed_tsupport χ.χ).isOpen_compl.mem_nhds h2)
      refine ⟨φ, hφ, (end_zero (W.w_pos m x).le).congr (s₁ := s) fun p hp => ?_⟩
      beta_reduce
      rw [Φ.push_pt χ hk u hx, sub_zero, Φ.push_off χ hk u (hs p hp).2]
  have h2 : ∀ y ∉ W.pts, SobInvHloc (ℓ + m) (Φ.push χ.χ hk u) y := fun y hy => Φ.push_hloc χ hk u hy
  refine ⟨mem_maps.2 ⟨EndSystem.continuous_of_classes hℓ h1 h2, fun x hx => Φ.push_pt χ hk u (Or.inl hx), fun x y hxy => ?_, h1, h2⟩, fun y hy => ?_⟩
  · rw [Φ.push_pt χ hk u (W.mem_pts_left hxy), Φ.push_pt χ hk u (W.mem_pts_right hxy)]
  · by_cases h : y ∈ tsupport χ.χ
    · rw [push, map_smul, Φ.proj_frame (χ.supp h) hy]
    · rw [Φ.push_off χ hk u h, map_zero]

/-- The form with the value `u` on `∂_s`. -/
def pushF (χ : X.S → ℝ) {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) (u : Mdl.Sp V k hd) (y : X.S) : E2 →L[ℝ] F :=
  open Classical in if y ∈ W.pts then 0 else B.antiForm Φ.φ y (Φ.push χ hk u y)

lemma pushF_off (χ : W.Cut Φ.U) {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) (u : Mdl.Sp V k hd) (hy : y ∉ tsupport χ.χ) : Φ.pushF χ.χ hk u y = 0 := by
  rw [pushF, Φ.push_off χ hk u hy, map_zero, ite_self]

lemma pushF_ds (χ : W.Cut Φ.U) {k : ℕ} {d : ℝ} {hd : 0 ≤ d} (hk : 2 ≤ k) (u : Mdl.Sp V k hd) (hy : y ∈ Φ.U) (hW : y ∉ W.pts) :
    Φ.pushF χ.χ hk u y (X.ds Φ.φ y) = Φ.push χ.χ hk u y := by
  rw [pushF, if_neg hW, antiForm_ds B Φ.hφ (Φ.sub hy) (Φ.ne_zero hy hW), push, map_smul, Φ.proj_frame hy hW]

/-- **The way back to the forms.** -/
theorem pushF_mem (χ : W.Cut Φ.U) (hℓ : 2 ≤ ℓ) {hd : 0 ≤ W.w m Φ.x} (u : Mdl.Sp V (ℓ + m) hd) :
    Φ.pushF χ.χ (show 2 ≤ ℓ + m by omega) u ∈ B.forms ℓ m := by
  have hk : 2 ≤ ℓ + m := by omega
  have hf : B.IsForm (Φ.pushF χ.χ hk u) := ⟨fun y hy v => by
    by_cases h : y ∈ tsupport χ.χ
    · rw [pushF, if_neg hy]; exact antiForm_anti B hy Φ.hφ (Φ.sub (χ.supp h)) _ v
    · rw [Φ.pushF_off χ hk u h]; simp, fun y hy => if_pos hy⟩
  refine mem_forms.2 ⟨hf, fun x hx => ?_, fun y hy => ?_⟩
  · by_cases hxx : x = Φ.x
    · subst hxx
      by_cases h : Φ.x ∈ tsupport χ.χ
      · obtain ⟨s, hs⟩ := Φ.exists_ge (Φ.isOpen.mem_nhds (χ.supp h))
        exact ⟨Φ.φ, Φ.hφ, (Φ.push_end χ hk u hx).congr (s₁ := s) fun p hp => (Φ.pushF_ds χ hk u (hs p hp).2.1 (hs p hp).2.2).symm⟩
      · obtain ⟨s, hs⟩ := Φ.hφ.exists_polar_nhds ((isClosed_tsupport χ.χ).isOpen_compl.mem_nhds h)
        exact ⟨Φ.φ, Φ.hφ, (end_zero (W.w_pos m _).le).congr (s₁ := s) fun p hp => by rw [Φ.pushF_off χ hk u (hs p hp).2]; rfl⟩
    · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
      have h2 : x ∉ tsupport χ.χ := fun h => hxx (Φ.pt x (χ.supp h) hx)
      obtain ⟨s, hs⟩ := hφ.exists_polar_nhds ((isClosed_tsupport χ.χ).isOpen_compl.mem_nhds h2)
      exact ⟨φ, hφ, (end_zero (W.w_pos m x).le).congr (s₁ := s) fun p hp => by rw [Φ.pushF_off χ hk u (hs p hp).2]; rfl⟩
  · by_cases h : y ∈ tsupport χ.χ
    · have hU := χ.supp h
      refine hloc_of_ds hf hy Φ.hφ (Φ.sub hU) (Φ.ne_zero hU hy) (NodedSurface.hloc_congr (Φ.push_hloc χ hk u hy) ?_)
      filter_upwards [Φ.isOpen.mem_nhds hU, EndSystem.eventually_notMem hy] with z h1 h2 using (Φ.pushF_ds χ hk u h1 h2).symm
    · obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
      refine ⟨φ, hφ, NodedSurface.hloc_congr (NodedSurface.hloc_const (0 : F)) ?_⟩
      filter_upwards [(isClosed_tsupport χ.χ).isOpen_compl.mem_nhds h] with z hz
      rw [Φ.pushF_off χ hk u hz]; rfl

end Frame

end SFT.EndSystem.EndBundle
