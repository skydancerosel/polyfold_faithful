import SFT.Building.FormOperators
import SFT.Building.FormTransport

/-!
# Local formulas for the transport of forms: the points which are not on the necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 11; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3.6, the proof
of Proposition 3.39.

* `coordForm`: the anti-linear form with a given value on `∂_x`.
* **`IsTransport.exists_isTransferOn`**: `(t, η) ↦ μ(t, y) η(G(t, y)) ∘ R(t, y)` is an sc-smooth formula near a point `y₀` which is not in `W'`.
* `transportForm_eq`: its value; `isTransport_id`: an example.
* `isTransferOn_zero`: the formula `0`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

variable {X X' : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {W : EndSystem X} {W' : EndSystem X'} {ψ : OpenPartialHomeomorph X'.S ℂ} {c' y : X'.S}

/-- The anti-linear form at `y` with the value `a` on `∂_x`. -/
def coordForm (X' : NodedSurface) (J₀ : F →L[ℝ] F) (ψ : OpenPartialHomeomorph X'.S ℂ) (y : X'.S) : F →ₗ[ℝ] E2 →L[ℝ] F where
  toFun a := ((conjMul J₀).flip a).comp (X'.dφ ψ y)
  map_add' a b := by ext v; simp
  map_smul' r a := by ext v; simp

lemma coordForm_apply (a : F) (v : E2) : coordForm X' J₀ ψ y a v = conjMul J₀ (X'.dφ ψ y v) a := rfl

lemma coordForm_vec (hψ : X'.IsHolChart ψ c') (hy : y ∈ ψ.source) (a : F) : coordForm X' J₀ ψ y a (X'.vec ψ y 1) = a := by
  rw [coordForm_apply, hψ.dφ_vec hy, conjMul_apply]; simp

include hJ in
lemma coordForm_anti (hψ : X'.IsHolChart ψ c') (hy : y ∈ ψ.source) (a : F) (v : E2) : coordForm X' J₀ ψ y a (X'.j.J y v) = -J₀ (coordForm X' J₀ ψ y a v) := by
  have h2 : X'.dφ ψ y (X'.j.J y v) = Complex.I * X'.dφ ψ y v := (hψ.2.2 y hy).2 v
  rw [coordForm_apply, coordForm_apply, h2, conjMul_apply, conjMul_apply]
  simp only [map_sub, map_smul, hJ]
  simp [sub_eq_add_neg, add_comm]

/-- An anti-linear form is given by its value on `∂_x`. -/
lemma coordForm_eq (hψ : X'.IsHolChart ψ c') (hy : y ∈ ψ.source) {η : E2 →L[ℝ] F} (h : ∀ v, η (X'.j.J y v) = -J₀ (η v)) : coordForm X' J₀ ψ y (η (X'.vec ψ y 1)) = η :=
  ContinuousLinearMap.ext fun v => (form_apply h hψ hy v).symm

/-- **The formula `(t, η) ↦ μ(t, y) η(G(t, y)) ∘ R(t, y)`.** -/
def transportForm (X' : NodedSurface) (J₀ : F →L[ℝ] F) (ψ : OpenPartialHomeomorph X'.S ℂ) (G : P × X'.S → X.S) (R : P × X'.S → E2 →L[ℝ] E2) (μ : P × X'.S → ℝ) (t : P) :
    (X.S → E2 →L[ℝ] F) →ₗ[ℝ] X'.S → E2 →L[ℝ] F where
  toFun η y := coordForm X' J₀ ψ y (trVal X' ψ G R μ t η y)
  map_add' η η' := funext fun y => by simp only [trVal, Pi.add_apply, _root_.add_apply, smul_add, map_add]
  map_smul' c η := funext fun y => by simp only [trVal, Pi.smul_apply, _root_.smul_apply, RingHom.id_apply, smul_comm _ c, map_smul]

lemma IsTransferOn.mono {Λ : P → (X.S → E2 →L[ℝ] F) →ₗ[ℝ] X'.S → E2 →L[ℝ] F} {t₀ : P} {U V : Set X'.S} (h : IsTransferOn hJ δ h0 hmono W W' Λ t₀ U) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsTransferOn hJ δ h0 hmono W W' Λ t₀ V := by
  obtain ⟨-, ⟨O, a⟩, O', b⟩ := h
  exact ⟨hV, ⟨O, a.isOpen, a.mem, fun x hx y hy => a.anti x hx y (hVU hy), fun x hx y hy => a.zero x hx y (hVU hy), fun y hy => a.off y (hVU hy), fun y hy => a.cont y (hVU hy), fun y hy => a.ends y (hVU hy)⟩,
    O', b.isOpen, b.mem, fun x hx y hy => b.anti x hx y (hVU hy), fun x hx y hy => b.zero x hx y (hVU hy), fun y hy => b.off y (hVU hy), fun y hy => b.cont y (hVU hy), fun y hy => b.ends y (hVU hy)⟩

section Transport

variable {G : P × X'.S → X.S} {R : P × X'.S → E2 →L[ℝ] E2} {μ : P × X'.S → ℝ} {y₀ : X'.S} {t₀ : P}

theorem IsTransport.exists_level (hT : IsTransport W G R μ t₀ y₀) (hψ : X'.IsHolChart ψ c') (hy : y₀ ∈ ψ.source) (hyW : y₀ ∉ W'.pts) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓ3 : ℓ ≤ 3) :
    ∃ U : Set X'.S, IsOpen U ∧ y₀ ∈ U ∧ IsLocalFamilyOn W' J₀ ℓ δ h0 hmono (transferFam hJ W ℓ hℓ (transportForm X' J₀ ψ G R μ)) ((t₀, 0) : P × (W.cform hJ ℓ hℓ) 0) univ U := by
  set Z := (ScBanach.const P).prod (W.cform hJ ℓ hℓ)
  let x₀ : Z 0 := ((t₀, 0) : P × (W.cform hJ ℓ hℓ) 0)
  have hd := isScDomain_univ Z
  have hθ : IsScSmooth (F := ScBanach.const P) (univ : Set (Z 0)) fun x => x.1 := ((ScBanach.const P).prodFstOp _).isScSmooth hd
  have hu : IsScSmooth (F := W.cform hJ ℓ hℓ) (univ : Set (Z 0)) fun x => x.2 := ((ScBanach.const P).prodSndOp _).isScSmooth hd
  have h1 := IsTransport.scFormAt (δ := δ) (h0 := h0) (hmono := hmono) hJ hℓ hℓ3 (x₀ := x₀) (θ := fun x : Z 0 => x.1) hT isOpen_univ (mem_univ x₀) hθ hu hψ hy
  have h2 := IsTransport.continuousAt hJ hℓ (x₀ := x₀) (θ := fun x : Z 0 => x.1) hT isOpen_univ (mem_univ x₀) hθ (fun x : Z 0 => x.2) hψ hy
  have t1 : Tendsto (fun y : X'.S => (x₀, ψ y)) (𝓝 y₀) (𝓝 (x₀, ψ y₀)) := (continuousAt_const).prodMk_nhds (ψ.continuousAt hy)
  have t2 : Tendsto (fun y : X'.S => (x₀, y)) (𝓝 y₀) (𝓝 (x₀, y₀)) := (Continuous.prodMk_right x₀).continuousAt
  obtain ⟨U, hU, hUo, hyU⟩ := _root_.mem_nhds_iff.1 ((Filter.Eventually.and (ψ.open_source.mem_nhds hy) (EndSystem.eventually_notMem hyW)).and ((t1.eventually h1.eventually).and (t2.eventually h2.eventually_nhds)))
  have hread : ∀ x : Z 0, ∀ y ∈ ψ.source, transferFam hJ W ℓ hℓ (transportForm X' J₀ ψ G R μ) x y (X'.vec ψ y 1) =
      trVal X' ψ G R μ x.1 (fun y => (EndSystem.EndBundle.const W J₀ hJ).ev hℓ 0 y x.2) y := fun x y hy => coordForm_vec hψ hy _
  refine ⟨U, hUo, hyU, ⟨isOpen_univ, mem_univ _, fun x _ y hy _ v => coordForm_anti hJ hψ (hU hy).1.1 _ v, fun x _ y hy h => absurd h (hU hy).1.2, fun y hy _ => ?_, fun y hy _ => ?_, fun z hz h => absurd h (hU hz).1.2⟩⟩
  · refine ⟨ψ, c', hψ, (hU hy).1.1, (hU hy).2.1.congr ?_⟩
    filter_upwards [(continuousAt_snd (p := (x₀, ψ y))).eventually (ψ.open_target.mem_nhds (ψ.map_source (hU hy).1.1))] with q hq
    exact (hread q.1 _ (ψ.map_target hq)).symm
  · filter_upwards [(hU hy).2.2, (continuousAt_snd (p := (x₀, y))).eventually (ψ.open_source.mem_nhds (hU hy).1.1)] with q h3 h4
    exact ⟨ψ, c', hψ, h4, h3.congr (by filter_upwards [ψ.open_source.mem_nhds h4] with z hz using (hread q.1 z hz).symm)⟩

/-- **The transport near a point which is not in `W'`** is an sc-smooth formula, for both filtrations. -/
theorem IsTransport.exists_isTransferOn (hT : IsTransport W G R μ t₀ y₀) (hψ : X'.IsHolChart ψ c') (hy : y₀ ∈ ψ.source) (hyW : y₀ ∉ W'.pts) :
    ∃ U : Set X'.S, y₀ ∈ U ∧ IsTransferOn hJ δ h0 hmono W W' (transportForm X' J₀ ψ G R μ) t₀ U := by
  obtain ⟨U, a1, a2, a⟩ := hT.exists_level (δ := δ) (h0 := h0) (hmono := hmono) hJ hψ hy hyW (le_refl 2) (Nat.le_succ 2)
  obtain ⟨V, b1, b2, b⟩ := IsTransport.exists_level (δ := δ) (h0 := h0) (hmono := hmono) (W := W.raise) (W' := W'.raise) hJ ⟨hT.smooth, hT.notMem, hT.tangent, hT.inj, hT.coeff⟩ hψ hy hyW (Nat.le_succ 2) (le_refl 3)
  exact ⟨U ∩ V, ⟨a2, b2⟩, a1.inter b1, ⟨univ, a.isOpen, a.mem, fun x hx y hy => a.anti x hx y hy.1, fun x hx y hy => a.zero x hx y hy.1, fun y hy => a.off y hy.1, fun y hy => a.cont y hy.1, fun y hy => a.ends y hy.1⟩,
    univ, b.isOpen, b.mem, fun x hx y hy => b.anti x hx y hy.2, fun x hx y hy => b.zero x hx y hy.2, fun y hy => b.off y hy.2, fun y hy => b.cont y hy.2, fun y hy => b.ends y hy.2⟩

end Transport

/-- **The formula `0`.** -/
theorem isTransferOn_zero (t₀ : P) {U : Set X'.S} (hU : IsOpen U) : IsTransferOn hJ δ h0 hmono W W' (fun _ => 0) t₀ U := by
  have key : ∀ {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (W : EndSystem X) (W' : EndSystem X'), IsLocalFamilyOn W' J₀ ℓ δ h0 hmono (transferFam hJ W ℓ hℓ fun _ => 0) ((t₀, 0) : P × (W.cform hJ ℓ hℓ) 0) univ U := fun {ℓ} hℓ W W' =>
    ⟨isOpen_univ, mem_univ _, fun x _ y _ _ v => by simp [transferFam], fun x _ y _ _ => rfl, fun y _ _ => FormAt.zero hℓ, fun y _ _ => Eventually.of_forall fun _ => FormCont.zero, fun z hz hzW => by
      refine ⟨W'.cov.neck ⟨z, hzW⟩, 0, fun _ _ => 0, ⟨W'.cov.neck_hol _, W'.cov.neck_target _, fun y hy hys _ => congrArg Subtype.val (W'.cov.neck_sep ⟨z, hzW⟩ ⟨y, hy⟩ hys)⟩, le_rfl, isScCyl_zero hℓ (isScDomain_univ _), fun x _ => ⟨⟨continuous_const, fun _ _ => rfl⟩, fun p _ => rfl⟩⟩⟩
  exact ⟨hU, ⟨univ, key le_rfl W W'⟩, univ, key (Nat.le_succ 2) W.raise W'.raise⟩

/-- **The value of the formula**: an anti-linear form `η'` at `y` with `η'(v) = μ(t, y) η(G(t, y))(R(t, y) v)` is the value of `transportForm` at `y`. -/
theorem transportForm_eq (hψ : X'.IsHolChart ψ c') (hy : y ∈ ψ.source) {G : P × X'.S → X.S} {R : P × X'.S → E2 →L[ℝ] E2} {μ : P × X'.S → ℝ} {t : P} {η : X.S → E2 →L[ℝ] F} {η' : E2 →L[ℝ] F}
    (h : ∀ v, η' (X'.j.J y v) = -J₀ (η' v)) (hv : ∀ v, η' v = μ (t, y) • η (G (t, y)) (R (t, y) v)) : transportForm X' J₀ ψ G R μ t η y = η' := by
  change coordForm X' J₀ ψ y (trVal X' ψ G R μ t η y) = η'
  rw [trVal, ← hv, coordForm_eq hψ hy h]

/-- **An example**: the identity of `S`, with the derivative of the identity and the factor `1`. -/
theorem isTransport_id (t₀ : P) {y₀ : X.S} (hy : y₀ ∉ W.pts) : IsTransport W (fun q : P × X.S => q.2) (fun q => mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y : X.S => y) q.2) (fun _ => 1) t₀ y₀ where
  smooth := Eventually.of_forall fun _ => contMDiffAt_snd
  notMem := hy
  tangent := SmoothTangent.mfderiv (G := fun q : P × X.S => q.2) (Eventually.of_forall fun _ => contMDiffAt_snd)
  inj := by
    have h : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y : X.S => y) y₀ = ContinuousLinearMap.id ℝ E2 := mfderiv_id
    rw [h]; exact injective_id
  coeff := Eventually.of_forall fun _ => contMDiffAt_const

end SFT
