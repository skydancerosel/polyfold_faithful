import SFT.Building.FormWriting

/-!
# The transport of forms by smooth families of maps between surfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 11; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3.6, the proof
of Proposition 3.39, the points away from the necks.

Let `G(t, ·) : S' → S` be a smooth family of local diffeomorphisms near `y'₀`, `R(t, y') : T_{y'}S' → T_{G(t, y')}S` a smooth family of linear maps, `μ` a smooth function. For an sc-smooth family
`u(x)` of forms on `S` and sc-smooth parameters `θ(x)` the family `μ(θ(x), y') u(x)(G(θ(x), y')) ∘ R(θ(x), y')` is sc-smooth near `(x₀, y'₀)`, in a holomorphic coordinate.

* `contDiffAt_holRead`: a smooth family of linear maps between the tangent spaces in holomorphic coordinates.
* **`scFormAt_transport`**, `continuousAt_transport`.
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

variable {X X' : NodedSurface} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {φ φ' : OpenPartialHomeomorph X.S ℂ} {ψ : OpenPartialHomeomorph X'.S ℂ} {c : X.S} {c' : X'.S}

/-- The family of linear maps `R(t, y') : T_{y'}S' → T_{G(t, y')}S` in the coordinates `ψ` and `φ`. -/
def holRead (X X' : NodedSurface) (φ : OpenPartialHomeomorph X.S ℂ) (ψ : OpenPartialHomeomorph X'.S ℂ) (G : P × X'.S → X.S) (R : P × X'.S → E2 →L[ℝ] E2) (w : P × ℂ) : ℂ →L[ℝ] ℂ :=
  (X.dφ φ (G (w.1, ψ.symm w.2))).comp ((R (w.1, ψ.symm w.2)).comp (X'.vec ψ (ψ.symm w.2)))

/-- The inverse coordinate `ofPlane` read in a holomorphic coordinate. -/
lemma hasFDerivAt_ofPlane (hφ : X.IsHolChart φ c) {y₀ : X.S} (hy : y₀ ∈ φ.source) : ∀ᶠ ζ in 𝓝 (toPlane (A := E2) y₀ y₀), ContDiffAt ℝ ∞ (fun ζ => φ (ofPlane (A := E2) y₀ ζ)) ζ ∧
    fderiv ℝ (fun ζ => φ (ofPlane (A := E2) y₀ ζ)) ζ = (X.dφ φ (ofPlane (A := E2) y₀ ζ)).comp (dOf (A := E2) y₀ ζ) := by
  filter_upwards [contMDiffAt_ofPlane (A := E2) y₀, (tendsto_ofPlane (A := E2) y₀).eventually (φ.open_source.mem_nhds hy)] with ζ h1 h2
  refine ⟨contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := φ) ζ (hφ.smooth _ h2) h1), ?_⟩
  have h3 := mfderiv_comp ζ (hφ.hasMFDerivAt h2).mdifferentiableAt (h1.mdifferentiableAt (by simp))
  rw [← mfderiv_eq_fderiv]
  refine Eq.trans h3 ?_
  rw [(hφ.hasMFDerivAt h2).mfderiv]; rfl

lemma hasFDerivAt_toPlane (hψ : X'.IsHolChart ψ c') {y₀ : X'.S} (hy : y₀ ∈ ψ.source) : ∀ᶠ z in 𝓝 (ψ y₀), ContDiffAt ℝ ∞ (fun z => toPlane (A := E2) y₀ (ψ.symm z)) z ∧
    fderiv ℝ (fun z => toPlane (A := E2) y₀ (ψ.symm z)) z = (dTo (A := E2) y₀ (ψ.symm z)).comp (X'.vec ψ (ψ.symm z)) := by
  have t : Tendsto ψ.symm (𝓝 (ψ y₀)) (𝓝 y₀) := by have := ψ.continuousAt_symm (ψ.map_source hy); rwa [ContinuousAt, ψ.left_inv hy] at this
  filter_upwards [t.eventually (contMDiffAt_toPlane (A := E2) y₀), ψ.open_target.mem_nhds (ψ.map_source hy)] with z h1 h2
  have h4 := hψ.smooth_symm z h2
  refine ⟨contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := toPlane (A := E2) y₀) z h1 h4), ?_⟩
  have h3 := mfderiv_comp z (h1.mdifferentiableAt (by simp)) (h4.mdifferentiableAt (by simp))
  rw [← mfderiv_eq_fderiv]
  refine Eq.trans h3 ?_
  have h5 : X'.vec ψ (ψ.symm z) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ψ.symm z := by rw [NodedSurface.vec, ψ.right_inv h2]
  rw [h5]; rfl

/-- **Smooth families of linear maps in holomorphic coordinates.** -/
theorem contDiffAt_holRead {G : P × X'.S → X.S} {R : P × X'.S → E2 →L[ℝ] E2} {p₀ : P} {y₀ : X'.S} (hR : SmoothTangent (A := E2) (A₁ := E2) G R p₀ y₀)
    (hG : ∀ᶠ y in 𝓝 (p₀, y₀), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ G y) (hφ : X.IsHolChart φ c) (hψ : X'.IsHolChart ψ c') (h0 : G (p₀, y₀) ∈ φ.source) (hy : y₀ ∈ ψ.source) :
    ∀ᶠ w in 𝓝 (p₀, ψ y₀), ContDiffAt ℝ ∞ (holRead X X' φ ψ G R) w := by
  set y₁ := G (p₀, y₀) with hy₁
  have t : Tendsto ψ.symm (𝓝 (ψ y₀)) (𝓝 y₀) := by have := ψ.continuousAt_symm (ψ.map_source hy); rwa [ContinuousAt, ψ.left_inv hy] at this
  have t2 : Tendsto (fun w : P × ℂ => w.2) (𝓝 (p₀, ψ y₀)) (𝓝 (ψ y₀)) := continuousAt_snd
  have t1 : Tendsto (fun w : P × ℂ => w.1) (𝓝 (p₀, ψ y₀)) (𝓝 p₀) := continuousAt_fst
  have tj : Tendsto (fun w : P × ℂ => ((w.1, ψ.symm w.2) : P × X'.S)) (𝓝 (p₀, ψ y₀)) (𝓝 (p₀, y₀)) := t1.prodMk_nhds (t.comp t2)
  have tι : Tendsto (fun w : P × ℂ => ((w.1, toPlane (A := E2) y₀ (ψ.symm w.2)) : P × ℂ)) (𝓝 (p₀, ψ y₀)) (𝓝 (p₀, toPlane (A := E2) y₀ y₀)) :=
    t1.prodMk_nhds ((continuousAt_toPlane (A := E2) y₀).tendsto.comp (t.comp t2))
  have tG : Tendsto (fun w : P × ℂ => G (w.1, ψ.symm w.2)) (𝓝 (p₀, ψ y₀)) (𝓝 y₁) := hG.self_of_nhds.continuousAt.tendsto.comp tj
  have tζ := (continuousAt_toPlane (A := E2) y₁).tendsto.comp tG
  have cG : ∀ᶠ w : P × ℂ in 𝓝 (p₀, ψ y₀), ContDiffAt ℝ ∞ (fun w : P × ℂ => toPlane (A := E2) y₁ (G (w.1, ψ.symm w.2))) w := by
    filter_upwards [tj.eventually hG, tG.eventually (contMDiffAt_toPlane (A := E2) y₁), t2.eventually (ψ.open_target.mem_nhds (ψ.map_source hy))] with w h1 h2 h3
    refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := toPlane (A := E2) y₁) w h2 (ContMDiffAt.comp (g := G) (f := fun w : P × ℂ => ((w.1, ψ.symm w.2) : P × X'.S)) w h1 ?_))
    exact contDiffAt_fst.contMDiffAt.prodMk (ContMDiffAt.comp (g := ψ.symm) w (hψ.smooth_symm _ h3) contDiffAt_snd.contMDiffAt)
  have key : ∀ᶠ w : P × ℂ in 𝓝 (p₀, ψ y₀), holRead X X' φ ψ G R w =
      (fderiv ℝ (fun ζ => φ (ofPlane (A := E2) y₁ ζ)) (toPlane (A := E2) y₁ (G (w.1, ψ.symm w.2)))).comp
        (((dTo (A := E2) y₁ (G (w.1, ofPlane (A := E2) y₀ (toPlane (A := E2) y₀ (ψ.symm w.2))))).comp
          ((R (w.1, ofPlane (A := E2) y₀ (toPlane (A := E2) y₀ (ψ.symm w.2)))).comp (dOf (A := E2) y₀ (toPlane (A := E2) y₀ (ψ.symm w.2))))).comp
          (fderiv ℝ (fun z => toPlane (A := E2) y₀ (ψ.symm z)) w.2)) := by
    filter_upwards [tζ.eventually (hasFDerivAt_ofPlane hφ h0), t2.eventually (hasFDerivAt_toPlane hψ hy), tG.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) y₁),
      (t.comp t2).eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E2)) y₀), tG.eventually (eventually_dOf_dTo (A := E2) y₁), (t.comp t2).eventually (eventually_dOf_dTo (A := E2) y₀)]
      with w h1 h2 h3 h4 h5 h6
    simp only [comp_apply] at h1 h4 h6
    rw [h1.2, h2.2, ofPlane_toPlane h3, ofPlane_toPlane h4]
    ext1 v
    have h7 := fun v => congrArg (fun L : E2 →L[ℝ] E2 => L v) h5
    have h8 := fun v => congrArg (fun L : E2 →L[ℝ] E2 => L v) h6
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h7 h8
    simp only [holRead, ContinuousLinearMap.comp_apply, h7, h8]
  filter_upwards [key.eventually_nhds, tι.eventually hR, cG, tζ.eventually (hasFDerivAt_ofPlane hφ h0).eventually_nhds, t2.eventually (hasFDerivAt_toPlane hψ hy)] with w h1 h2 h3 h4 h5
  refine ContDiffAt.congr_of_eventuallyEq ?_ h1
  have h6 : ContDiffAt ℝ ∞ (fun ζ => fderiv ℝ (fun ζ => φ (ofPlane (A := E2) y₁ ζ)) ζ) (toPlane (A := E2) y₁ (G (w.1, ψ.symm w.2))) := h4.self_of_nhds.1.fderiv_right (m := ∞) (by simp)
  have h7 : ContDiffAt ℝ ∞ (fun z => fderiv ℝ (fun z => toPlane (A := E2) y₀ (ψ.symm z)) z) w.2 := h5.1.fderiv_right (m := ∞) (by simp)
  have h8 : ContDiffAt ℝ ∞ (fun w : P × ℂ => ((w.1, toPlane (A := E2) y₀ (ψ.symm w.2)) : P × ℂ)) w := contDiffAt_fst.prodMk (h5.1.comp w contDiffAt_snd)
  have h9 : ContDiffAt ℝ ∞ (fun w : P × ℂ => (dTo (A := E2) y₁ (G (w.1, ofPlane (A := E2) y₀ (toPlane (A := E2) y₀ (ψ.symm w.2))))).comp
      ((R (w.1, ofPlane (A := E2) y₀ (toPlane (A := E2) y₀ (ψ.symm w.2)))).comp (dOf (A := E2) y₀ (toPlane (A := E2) y₀ (ψ.symm w.2))))) w :=
    ContDiffAt.comp (g := fun w : P × ℂ => (dTo (A := E2) y₁ (G (w.1, ofPlane (A := E2) y₀ w.2))).comp ((R (w.1, ofPlane (A := E2) y₀ w.2)).comp (dOf (A := E2) y₀ w.2)))
      (f := fun w : P × ℂ => ((w.1, toPlane (A := E2) y₀ (ψ.symm w.2)) : P × ℂ)) w h2 h8
  exact (h6.comp w h3).clm_comp (h9.clm_comp (h7.comp w contDiffAt_snd))

/-! ## 2. The transport -/

section Transport

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {W : EndSystem X}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {Z : ScBanach} {x₀ : Z 0} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (hℓ3 : ℓ ≤ 3) {O : Set (Z 0)}
  {G : P × X'.S → X.S} {R : P × X'.S → E2 →L[ℝ] E2} {μ : P × X'.S → ℝ} {y₀ : X'.S} {θ : Z 0 → P}

/-- **The data for the transport of forms near `y₀ ∈ S'`**, at the parameter `t₀`: a smooth family `G` of local diffeomorphisms, a smooth family `R` of linear maps between the tangent spaces, and
a smooth function `μ`. -/
structure IsTransport (W : EndSystem X) (G : P × X'.S → X.S) (R : P × X'.S → E2 →L[ℝ] E2) (μ : P × X'.S → ℝ) (t₀ : P) (y₀ : X'.S) : Prop where
  smooth : ∀ᶠ y in 𝓝 (t₀, y₀), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ G y
  notMem : G (t₀, y₀) ∉ W.pts
  tangent : SmoothTangent (A := E2) (A₁ := E2) G R t₀ y₀
  inj : Injective (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => G (t₀, y)) y₀)
  coeff : ∀ᶠ y in 𝓝 (t₀, y₀), ContMDiffAt (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ) ∞ μ y

/-- The transported form: the value on `∂_x` in the coordinate `ψ`. -/
def trVal (X' : NodedSurface) (ψ : OpenPartialHomeomorph X'.S ℂ) (G : P × X'.S → X.S) (R : P × X'.S → E2 →L[ℝ] E2) (μ : P × X'.S → ℝ) (t : P) (η : X.S → E2 →L[ℝ] F) (y : X'.S) : F :=
  μ (t, y) • η (G (t, y)) (R (t, y) (X'.vec ψ y 1))

/-- The transported form in the coordinates `φ`, `ψ`. -/
lemma trVal_eq (hφ : X.IsHolChart φ c) {t : P} {η : X.S → E2 →L[ℝ] F} {z : ℂ} (h : ∀ v, η (G (t, ψ.symm z)) (X.j.J (G (t, ψ.symm z)) v) = -J₀ (η (G (t, ψ.symm z)) v))
    (hy : G (t, ψ.symm z) ∈ φ.source) : trVal X' ψ G R μ t η (ψ.symm z) = (μ (t, ψ.symm z) • conjMul J₀ (holRead X X' φ ψ G R (t, z) 1)) (read X φ η (φ (G (t, ψ.symm z)))) := by
  rw [trVal, form_apply h hφ hy]
  simp only [read, φ.left_inv hy, _root_.smul_apply]; rfl

namespace IsTransport

variable (hT : IsTransport W G R μ (θ x₀) y₀)
include hT hℓ3

/-- **The transport of an sc-smooth family of forms is sc-smooth** near `(x₀, y₀)`. -/
theorem scFormAt (hO : IsOpen O) (hx₀ : x₀ ∈ O) (hθ : IsScSmooth (F := ScBanach.const P) O θ) {u : Z 0 → (W.cform hJ ℓ hℓ) 0} (hu : IsScSmooth O u) (hψ : X'.IsHolChart ψ c') (hy : y₀ ∈ ψ.source) :
    ScFormAt ℓ δ h0 hmono (fun x z => trVal X' ψ G R μ (θ x) (fun y => (EndSystem.EndBundle.const W J₀ hJ).ev hℓ 0 y (u x)) (ψ.symm z)) x₀ (ψ y₀) := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart (G (θ x₀, y₀))
  have hz := ψ.map_source hy
  have e := ψ.left_inv hy
  have t : Tendsto ψ.symm (𝓝 (ψ y₀)) (𝓝 y₀) := by have := ψ.continuousAt_symm hz; rwa [ContinuousAt, e] at this
  have tj : Tendsto (fun w : P × ℂ => ((w.1, ψ.symm w.2) : P × X'.S)) (𝓝 (θ x₀, ψ y₀)) (𝓝 (θ x₀, y₀)) := continuousAt_fst.prodMk_nhds (t.comp continuousAt_snd)
  have tG : Tendsto (fun w : P × ℂ => G (w.1, ψ.symm w.2)) (𝓝 (θ x₀, ψ y₀)) (𝓝 (G (θ x₀, y₀))) := hT.smooth.self_of_nhds.continuousAt.tendsto.comp tj
  have hin : ∀ᶠ w : P × ℂ in 𝓝 (θ x₀, ψ y₀), w.2 ∈ ψ.target ∧ G (w.1, ψ.symm w.2) ∈ φ.source ∧ G (w.1, ψ.symm w.2) ∉ W.pts :=
    Filter.Eventually.and ((continuousAt_snd (p := (θ x₀, ψ y₀))).eventually (ψ.open_target.mem_nhds hz)) (tG.eventually (Filter.Eventually.and (φ.open_source.mem_nhds hφ.1) (EndSystem.eventually_notMem hT.notMem)))
  have hj : ∀ w : P × ℂ, w.2 ∈ ψ.target → ContMDiffAt 𝓘(ℝ, P × ℂ) (𝓘(ℝ, P).prod 𝓘(ℝ, E2)) ∞ (fun w : P × ℂ => ((w.1, ψ.symm w.2) : P × X'.S)) w := fun w hw =>
    contDiffAt_fst.contMDiffAt.prodMk (ContMDiffAt.comp (g := ψ.symm) w (hψ.smooth_symm _ hw) contDiffAt_snd.contMDiffAt)
  have h1 := scFormAt_ev (δ := δ) (h0 := h0) (hmono := hmono) hJ hℓ hℓ3 hO hx₀ hu hφ (φ.map_source hφ.1) (by rw [φ.left_inv hφ.1]; exact hT.notMem)
  have h2 := h1.comp hO hx₀ hθ (G := fun w : P × ℂ => φ (G (w.1, ψ.symm w.2))) (z₀ := ψ y₀) (by
    filter_upwards [hin, tj.eventually hT.smooth] with w h3 h4
    exact contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := φ) w (hφ.smooth _ h3.2.1) (ContMDiffAt.comp (g := G) w h4 (hj w h3.1)))) (by simp only [e]) (by
    have a1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ψ.symm (ψ y₀) (X'.vec ψ y₀) := hψ.hasMFDerivAt_symm hy
    have a2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => G (θ x₀, y)) y₀ :=
      (ContMDiffAt.comp (g := G) (f := fun y : X'.S => ((θ x₀, y) : P × X'.S)) y₀ hT.smooth.self_of_nhds (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp)
    have a3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => G (θ x₀, y)) (ψ.symm (ψ y₀)) (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun y => G (θ x₀, y)) y₀) := by rw [e]; exact a2.hasMFDerivAt
    have a4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (((fun y => G (θ x₀, y)) ∘ ψ.symm) (ψ y₀)) (X.dφ φ (G (θ x₀, y₀))) := by
      change HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ (G (θ x₀, ψ.symm (ψ y₀))) _
      rw [e]; exact hφ.hasMFDerivAt hφ.1
    have a5 := (a4.comp (ψ y₀) (a3.comp (ψ y₀) a1)).mfderiv
    intro v w hvw
    have a6 : fderiv ℝ (fun z => φ (G (θ x₀, ψ.symm z))) (ψ y₀) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ ∘ (fun y => G (θ x₀, y)) ∘ ψ.symm) (ψ y₀) := mfderiv_eq_fderiv.symm
    simp only at hvw
    rw [a6, a5] at hvw
    have a7 := congrArg (X.vec φ (G (θ x₀, y₀))) hvw
    have a8 := hT.inj ((hφ.vec_dφ hφ.1 _).symm.trans (a7.trans (hφ.vec_dφ hφ.1 _)))
    exact (hψ.dφ_vec hy v).symm.trans ((congrArg (X'.dφ ψ y₀) a8).trans (hψ.dφ_vec hy w)))
  have h3 := scFormAt_mulP h2 hℓ hℓ3 hO hx₀ hθ (Φ := fun w : P × ℂ => μ (w.1, ψ.symm w.2) • conjMul J₀ (holRead X X' φ ψ G R w 1)) (by
    filter_upwards [hin, tj.eventually hT.coeff, contDiffAt_holRead hT.tangent hT.smooth hφ hψ hφ.1 hy] with w h3 h4 h5
    exact (contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (g := μ) w h4 (hj w h3.1))).smul ((conjMul J₀).contDiff.contDiffAt.comp w (h5.clm_apply contDiffAt_const)))
  refine h3.congr ?_
  have tx : Tendsto (fun q : Z 0 × ℂ => ((θ q.1, q.2) : P × ℂ)) (𝓝 (x₀, ψ y₀)) (𝓝 (θ x₀, ψ y₀)) :=
    (((continuousOn_of_isScSmooth hθ).continuousAt (hO.mem_nhds hx₀)).tendsto.comp (continuousAt_fst (p := (x₀, ψ y₀)))).prodMk_nhds continuousAt_snd
  filter_upwards [tx.eventually hin] with q hq
  exact (trVal_eq (J₀ := J₀) hφ (((EndSystem.EndBundle.const W J₀ hJ).ev_mem_forms (u q.1)).1.anti _ hq.2.2) hq.2.1).symm

omit hℓ3 in
/-- The transported forms are continuous. -/
theorem continuousAt (hO : IsOpen O) (hx₀ : x₀ ∈ O) (hθ : IsScSmooth (F := ScBanach.const P) O θ) (u : Z 0 → (W.cform hJ ℓ hℓ) 0) (hψ : X'.IsHolChart ψ c') (hy : y₀ ∈ ψ.source) :
    ∀ᶠ q : Z 0 × X'.S in 𝓝 (x₀, y₀), ContinuousAt (trVal X' ψ G R μ (θ q.1) fun y => (EndSystem.EndBundle.const W J₀ hJ).ev hℓ 0 y (u q.1)) q.2 := by
  obtain ⟨φ, hφ⟩ := X.exists_isHolChart (G (θ x₀, y₀))
  have tx : Tendsto (fun q : Z 0 × X'.S => ((θ q.1, q.2) : P × X'.S)) (𝓝 (x₀, y₀)) (𝓝 (θ x₀, y₀)) :=
    (((continuousOn_of_isScSmooth hθ).continuousAt (hO.mem_nhds hx₀)).tendsto.comp (continuousAt_fst (p := (x₀, y₀)))).prodMk_nhds continuousAt_snd
  have tψ : Tendsto (fun w : P × X'.S => ((w.1, ψ w.2) : P × ℂ)) (𝓝 (θ x₀, y₀)) (𝓝 (θ x₀, ψ y₀)) := continuousAt_fst.prodMk_nhds ((ψ.continuousAt hy).tendsto.comp continuousAt_snd)
  have hin : ∀ᶠ w : P × X'.S in 𝓝 (θ x₀, y₀), w.2 ∈ ψ.source ∧ G w ∈ φ.source ∧ G w ∉ W.pts :=
    Filter.Eventually.and ((continuousAt_snd (p := (θ x₀, y₀))).eventually (ψ.open_source.mem_nhds hy))
      (hT.smooth.self_of_nhds.continuousAt.eventually (Filter.Eventually.and (φ.open_source.mem_nhds hφ.1) (EndSystem.eventually_notMem hT.notMem)))
  filter_upwards [tx.eventually hin.eventually_nhds, tx.eventually hT.smooth, tx.eventually hT.coeff, tx.eventually (tψ.eventually (contDiffAt_holRead hT.tangent hT.smooth hφ hψ hφ.1 hy))]
    with q h1 h2 h3 h4
  have hj : ContinuousAt (fun y : X'.S => ((θ q.1, y) : P × X'.S)) q.2 := (Continuous.prodMk_right (θ q.1)).continuousAt
  have h5 := h1.self_of_nhds
  have hη := (EndSystem.EndBundle.const W J₀ hJ).ev_mem_forms (u q.1)
  have c1 : ContinuousAt (fun z => (EndSystem.EndBundle.const W J₀ hJ).ev hℓ 0 z (u q.1) (X.vec φ z 1)) (G (θ q.1, q.2)) :=
    SobInvHloc.continuousAt (EndSystem.EndBundle.forms_hloc hη h5.2.2 hφ h5.2.1 (c := fun _ => 1) (Eventually.of_forall fun _ => contMDiffAt_const))
  have c2 : ContinuousAt (fun y => G (θ q.1, y)) q.2 := ContinuousAt.comp (g := G) h2.continuousAt hj
  have c3 : ContinuousAt (fun y => holRead X X' φ ψ G R (θ q.1, ψ y)) q.2 :=
    ContinuousAt.comp (g := holRead X X' φ ψ G R) (f := fun y => ((θ q.1, ψ y) : P × ℂ)) h4.continuousAt ((continuousAt_const).prodMk (ψ.continuousAt h5.1))
  have c4 : ContinuousAt (fun y => μ (θ q.1, y)) q.2 := ContinuousAt.comp (g := μ) h3.continuousAt hj
  refine ContinuousAt.congr (f := fun y => (μ (θ q.1, y) • conjMul J₀ (holRead X X' φ ψ G R (θ q.1, ψ y) 1)) ((EndSystem.EndBundle.const W J₀ hJ).ev hℓ 0 (G (θ q.1, y)) (u q.1) (X.vec φ (G (θ q.1, y)) 1)))
    ((c4.smul ((conjMul J₀).continuous.continuousAt.comp (c3.clm_apply continuousAt_const))).clm_apply (ContinuousAt.comp (f := fun y => G (θ q.1, y)) c1 c2)) ?_
  filter_upwards [hj.eventually h1] with y h6
  have e := ψ.left_inv h6.1
  have h7 := trVal_eq (X' := X') (ψ := ψ) (R := R) (μ := μ) (J₀ := J₀) hφ (t := θ q.1) (z := ψ y) (η := fun y => (EndSystem.EndBundle.const W J₀ hJ).ev hℓ 0 y (u q.1))
    (by rw [e]; exact hη.1.anti _ h6.2.2) (by rw [e]; exact h6.2.1)
  rw [e] at h7
  rw [h7]; simp only [read, φ.left_inv h6.2.1]

end IsTransport

end Transport

end SFT
