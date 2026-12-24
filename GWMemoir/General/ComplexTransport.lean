import GWMemoir.General.ExponentialNeighbourhoods
import GWMemoir.ComplexTransport

/-!
# The complex transport `Γ` on an arbitrary closed manifold (Memoir p. 93, (4.17), p. 114)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6, pp. 93–96, and §4.4,
pp. 114–115.

`GWMemoir.LocalAddition.transport` is the complex-linear part
`Γ(ex(p, v), p) = ½ (T - J(ex(p, v)) T J(p))`, `T = d(ex_p)(v)`; it intertwines `J(p)` and
`J(ex(p, v))`, and `Γ = id` for `v = 0`, on every `Q`.  `GWMemoir.ComplexTransport` proves its
smoothness and invertibility on the model space.  Here they are proved for every manifold `Q`.
Linear maps `T_p Q → T_q Q` are read in the coordinates of the tangent spaces
(`inTC`, Mathlib's `inTangentCoordinates`), as in `AlmostComplexStructure.smooth`.

Main results.

* `contMDiffAt_dex`, **`contMDiffAt_transport`**: `d(ex_p)(v)` and `Γ` are smooth in `(p, v) ∈ O`;
  `contMDiffAt_transport_apply`: `Γ` maps smooth families of vectors to such families.
* `isOpen_transportUnits`, `zeroAt_mem_transportUnits`, `contMDiffAt_transport_inverse`: `Γ` is
  invertible on an open neighbourhood of the zero section, with smooth inverse.
  **`exists_expRadius_transport`**: for a closed `Q`, for all `|v|_g < ε`.  On p. 114 `Γ(p, q)` is
  invertible for every pair; as in `GWMemoir.ComplexTransport` this is read for close pairs.
* `chartStructure J ψ`: the structure `J` in a chart `ψ` onto `E`; **`transport_in_chart`**: where
  `ex` is affine in `ψ`, `Γ` in the chart is `½ (1 - J_ψ(ψ q) J_ψ(ψ p)) = gammaFlat J_ψ`, so that
  the results on `A`, `B` of p. 115 in `GWMemoir.ComplexTransport` apply;
  `dchart_transport_of_readJ_eq`: it is the identity in the chart when `J` is constant there.
* `pairTransport`: the two-point form `Γ(q, p)` for close pairs, complex linear, the identity on the
  diagonal and smooth (`pairTransport_comp_J`, `pairTransport_self`, `contMDiffAt_pairTransport`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option autoImplicit false

open scoped Manifold ContDiff ENNReal
open Set Function Bundle Topology Filter

noncomputable section

namespace GWMemoir.General

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

/-! ## 1. Families of linear maps between tangent spaces, in coordinates -/

section Coordinates

variable {N : Type*} {M₁ M₂ M₃ : Type} [TopologicalSpace M₁] [ChartedSpace E M₁]
  [IsManifold 𝓘(ℝ, E) ∞ M₁] [TopologicalSpace M₂] [ChartedSpace E M₂] [IsManifold 𝓘(ℝ, E) ∞ M₂]
  [TopologicalSpace M₃] [ChartedSpace E M₃] [IsManifold 𝓘(ℝ, E) ∞ M₃]

/-- `inTangentCoordinates` with all models equal to `𝓘(ℝ, E)`. -/
abbrev inTC (f : N → M₁) (g : N → M₂) (φ : N → E →L[ℝ] E) : N → N → E →L[ℝ] E :=
  inTangentCoordinates 𝓘(ℝ, E) 𝓘(ℝ, E) f g φ

theorem inTC_comp {f : N → M₁} {g : N → M₂} {h : N → M₃} {φ ψ : N → E →L[ℝ] E} {x₀ x : N}
    (hf : f x ∈ (chartAt E (f x₀)).source) (hg : g x ∈ (chartAt E (g x₀)).source)
    (hh : h x ∈ (chartAt E (h x₀)).source) :
    inTC f h (fun x => (ψ x).comp (φ x)) x₀ x = (inTC g h ψ x₀ x).comp (inTC f g φ x₀ x) := by
  rw [inTC, inTC, inTC, inTangentCoordinates_eq _ _ _ hf hh, inTangentCoordinates_eq _ _ _ hg hh,
    inTangentCoordinates_eq _ _ _ hf hg]
  ext v
  simp only [ContinuousLinearMap.comp_apply]
  congr 2
  rw [(tangentBundleCore 𝓘(ℝ, E) M₂).coordChange_comp _ _ _ _ ⟨⟨?_, ?_⟩, ?_⟩,
    (tangentBundleCore 𝓘(ℝ, E) M₂).coordChange_self _ _ ?_]
  · exact mem_chart_source E (g x)
  · exact mem_chart_source E (g x)
  · exact hg
  · exact mem_chart_source E (g x)

theorem inTC_id {f : N → M₁} {x₀ x : N} (hf : f x ∈ (chartAt E (f x₀)).source) :
    inTC f f (fun _ => ContinuousLinearMap.id ℝ E) x₀ x = ContinuousLinearMap.id ℝ E := by
  rw [inTC, inTangentCoordinates_eq _ _ _ hf hf]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [(tangentBundleCore 𝓘(ℝ, E) M₁).coordChange_comp _ _ _ _ ⟨⟨?_, ?_⟩, ?_⟩,
    (tangentBundleCore 𝓘(ℝ, E) M₁).coordChange_self _ _ ?_]
  · exact hf
  · exact hf
  · exact mem_chart_source E (f x)
  · exact hf

theorem inTC_complexPart {f : N → M₁} {g : N → M₂} {J₀ J₁ T : N → E →L[ℝ] E} {x₀ x : N}
    (hf : f x ∈ (chartAt E (f x₀)).source) (hg : g x ∈ (chartAt E (g x₀)).source) :
    inTC f g (fun x => complexPart (J₀ x) (J₁ x) (T x)) x₀ x =
      complexPart (inTC f f J₀ x₀ x) (inTC g g J₁ x₀ x) (inTC f g T x₀ x) := by
  have h1 : inTC f g (fun x => (J₁ x).comp ((T x).comp (J₀ x))) x₀ x =
      (inTC g g J₁ x₀ x).comp ((inTC f g T x₀ x).comp (inTC f f J₀ x₀ x)) := by
    rw [inTC_comp (φ := fun x => (T x).comp (J₀ x)) hf hg hg, inTC_comp hf hf hg]
  rw [complexPart, ← h1]
  simp only [inTC, inTangentCoordinates_eq _ _ _ hf hg, complexPart]
  ext v
  simp

/-- Invertibility can be tested in coordinates. -/
theorem isUnit_inTC_iff {f : N → M₁} {g : N → M₂} {φ : N → E →L[ℝ] E} {x₀ x : N}
    (hf : f x ∈ (chartAt E (f x₀)).source) (hg : g x ∈ (chartAt E (g x₀)).source) :
    IsUnit (inTC f g φ x₀ x) ↔ IsUnit (φ x) := by
  have hcc : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      (i j : atlas E M) (y : M), y ∈ i.1.source → y ∈ j.1.source →
      ((tangentBundleCore 𝓘(ℝ, E) M).coordChange j i y).comp
        ((tangentBundleCore 𝓘(ℝ, E) M).coordChange i j y) = 1 := by
    intro M _ _ _ i j y hi hj
    ext v
    change (tangentBundleCore 𝓘(ℝ, E) M).coordChange j i y
      ((tangentBundleCore 𝓘(ℝ, E) M).coordChange i j y v) = v
    rw [(tangentBundleCore 𝓘(ℝ, E) M).coordChange_comp _ _ _ _ ⟨⟨hi, hj⟩, hi⟩,
      (tangentBundleCore 𝓘(ℝ, E) M).coordChange_self _ _ hi]
  have hu : ∀ {M : Type} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
      (i j : atlas E M) (y : M), y ∈ i.1.source → y ∈ j.1.source →
      IsUnit ((tangentBundleCore 𝓘(ℝ, E) M).coordChange i j y) := by
    intro M _ _ _ i j y hi hj
    exact ⟨⟨_, _, hcc j i y hj hi, hcc i j y hi hj⟩, rfl⟩
  rw [inTC, inTangentCoordinates_eq _ _ _ hf hg]
  have h1 := hu (achart E (g x)) (achart E (g x₀)) (g x) (mem_chart_source E (g x)) hg
  have h2 := hu (achart E (f x₀)) (achart E (f x)) (f x) hf (mem_chart_source E (f x))
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  rw [← ha, ← hb]
  change IsUnit ((a : E →L[ℝ] E) * (φ x * (b : E →L[ℝ] E))) ↔ _
  rw [Units.isUnit_units_mul, Units.isUnit_mul_units]

theorem inTC_ringInverse {f : N → M₁} {g : N → M₂} {φ : N → E →L[ℝ] E} {x₀ x : N}
    (hf : f x ∈ (chartAt E (f x₀)).source) (hg : g x ∈ (chartAt E (g x₀)).source)
    (hφ : IsUnit (φ x)) :
    inTC g f (fun x => Ring.inverse (φ x)) x₀ x = Ring.inverse (inTC f g φ x₀ x) := by
  have hu := (isUnit_inTC_iff (φ := φ) hf hg).2 hφ
  have h1 : (inTC g f (fun x => Ring.inverse (φ x)) x₀ x) * (inTC f g φ x₀ x) = 1 := by
    have h2 := inTC_comp (φ := φ) (ψ := fun x => Ring.inverse (φ x)) hf hg hf
    change (inTC g f (fun x => Ring.inverse (φ x)) x₀ x).comp (inTC f g φ x₀ x) = 1
    rw [← h2]
    have h3 : (Ring.inverse (φ x)).comp (φ x) = ContinuousLinearMap.id ℝ E :=
      Ring.inverse_mul_cancel _ hφ
    have h4 := inTC_id (E := E) (f := f) hf
    simp only [inTC, inTangentCoordinates] at h4 ⊢
    rw [h3]
    exact h4
  exact ((Ring.inverse_mul_cancel _ hu) ▸ h1 |> fun h => hu.mul_right_cancel h)

end Coordinates

/-! ## 2. Smoothness of `d(ex_p)(v)` and of `Γ` -/

section Transport

variable (L : LocalAddition E Q) (J : AlmostComplexStructure E Q)

theorem eventually_mem_chart {N : Type*} [TopologicalSpace N] {M : Type} [TopologicalSpace M]
    [ChartedSpace E M] {f : N → M} {x₀ : N} (hf : ContinuousAt f x₀) :
    ∀ᶠ x in 𝓝 x₀, f x ∈ (chartAt E (f x₀)).source :=
  hf.eventually_mem (chart_source_mem_nhds E (f x₀))

theorem contMDiffAt_ex_of_mem {x : TangentBundle 𝓘(ℝ, E) Q} (hx : x ∈ L.O) :
    ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ L.ex x :=
  L.smooth.contMDiffAt (L.isOpen.mem_nhds hx)

/-- **`(p, v) ↦ d(ex_p)(v)` is smooth on `O`**, in coordinates. -/
theorem contMDiffAt_dex {x₀ : TangentBundle 𝓘(ℝ, E) Q} (hx₀ : x₀ ∈ L.O) :
    ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTC (fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) L.ex (fun x => L.dex x.proj x.2) x₀)
      x₀ := by
  set e := chartAt E x₀.proj
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q := IsManifold.chart_mem_maximalAtlas _
  have hq : x₀.proj ∈ e.source := mem_chart_source E x₀.proj
  set T := tangentChart e he
  have hx0 : x₀ ∈ T.source := hq
  let F : TangentBundle 𝓘(ℝ, E) Q → E → Q := fun x w => L.ex (T.symm (e x.proj, w))
  have hTT : T.symm (e x₀.proj, vecCoord e x₀) = x₀ := T.left_inv hx0
  have hF : ContMDiffAt (𝓘(ℝ, E).tangent.prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ (Function.uncurry F)
      (x₀, vecCoord e x₀) := by
    have h1 : ContMDiffAt (𝓘(ℝ, E).tangent.prod 𝓘(ℝ, E)) 𝓘(ℝ, E × E) ∞
        (fun y : TangentBundle 𝓘(ℝ, E) Q × E => (e y.1.proj, y.2)) (x₀, vecCoord e x₀) :=
      (((contMDiffOn_baseCoord he).contMDiffAt ((isOpen_over e).mem_nhds hq)).comp
        (x₀, vecCoord e x₀) contMDiffAt_fst).prodMk_space contMDiffAt_snd
    have h2 : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E).tangent ∞ T.symm (e x₀.proj, vecCoord e x₀) :=
      (contMDiffOn_tangentChart_symm he).contMDiffAt
        (T.open_target.mem_nhds (T.map_source hx0))
    have h3 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ L.ex
        (T.symm (e x₀.proj, vecCoord e x₀)) := by
      rw [hTT]; exact contMDiffAt_ex_of_mem L hx₀
    exact ContMDiffAt.comp (g := L.ex) _ h3 (ContMDiffAt.comp (g := T.symm) _ h2 h1)
  have hv : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ (vecCoord e) x₀ :=
    (contMDiffOn_vecCoord he).contMDiffAt ((isOpen_over e).mem_nhds hq)
  have hA := ContMDiffAt.mfderiv (m := ∞) F (vecCoord e) hF hv (by simp)
  have hB : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTC (fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) (fun x => e x.proj)
        (fun x => dchart e x.proj) x₀) x₀ :=
    ((contMDiffAt_of_mem_maximalAtlas he hq).mfderiv_const (m := ∞) (by simp)).comp x₀
      contMDiff_proj.contMDiffAt
  have hexc : ContinuousAt L.ex x₀ := (contMDiffAt_ex_of_mem L hx₀).continuousAt
  refine (hA.clm_comp hB).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_over e).mem_nhds hq, eventually_mem_chart (E := E) hexc,
    L.isOpen.mem_nhds hx₀] with x hx hxe hxO
  have hTx : T.symm (e x.proj, vecCoord e x) = x := T.left_inv hx
  have hFx : F x (vecCoord e x) = L.ex x := by
    change L.ex (T.symm (e x.proj, vecCoord e x)) = _
    rw [hTx]
  have hdex : L.dex x.proj x.2 =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F x) (vecCoord e x) : E →L[ℝ] E).comp
        (dchart e x.proj : E →L[ℝ] E) := by
    let v : E := x.2
    let A : E →L[ℝ] E := dchart e x.proj
    have h1 : (fun w : E => L.ex ⟨x.proj, w⟩) = F x ∘ (A : E → E) := by
      funext w
      have : T.symm (e x.proj, dchart e x.proj w) = ⟨x.proj, w⟩ :=
        T.left_inv (x := ⟨x.proj, w⟩) hx
      change _ = L.ex (T.symm (e x.proj, dchart e x.proj w))
      rw [this]
    have h2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (F x) (A v) := by
      have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E × E) ∞ (fun w : E => (e x.proj, w)) (vecCoord e x) :=
        (contDiffAt_const.prodMk contDiffAt_id).contMDiffAt
      have h4 : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E).tangent ∞ T.symm (e x.proj, vecCoord e x) :=
        (contMDiffOn_tangentChart_symm he).contMDiffAt
          (T.open_target.mem_nhds (T.map_source hx))
      have h5 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ L.ex (T.symm (e x.proj, vecCoord e x)) := by
        rw [hTx]; exact contMDiffAt_ex_of_mem L hxO
      have h6 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun w : E => T.symm (e x.proj, w))
          (vecCoord e x) := ContMDiffAt.comp (g := T.symm) (vecCoord e x) h4 h3
      have h7 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (F x) (vecCoord e x) :=
        ContMDiffAt.comp (g := L.ex) (vecCoord e x) h5 h6
      exact h7.mdifferentiableAt (by simp)
    have h3 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (A : E → E) v A := A.hasFDerivAt.hasMFDerivAt
    have h4 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (F x ∘ (A : E → E)) v
        (((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F x) (A v) : E →L[ℝ] E).comp A : E →L[ℝ] E)) :=
      HasMFDerivAt.comp v h2.hasMFDerivAt h3
    have h5 := h4.mfderiv
    rw [← h1] at h5
    exact h5
  have hcomp := inTC_comp (N := TangentBundle 𝓘(ℝ, E) Q) (x₀ := x₀) (x := x)
    (f := fun x => x.proj) (g := fun x => vecCoord e x) (h := fun x => F x (vecCoord e x))
    (φ := fun x => (dchart e x.proj : E →L[ℝ] E))
    (ψ := fun x => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F x) (vecCoord e x) : E →L[ℝ] E))
    hx (by rw [chartAt_self_eq]; trivial)
    (by rw [hFx, show F x₀ (vecCoord e x₀) = L.ex x₀ by
          change L.ex (T.symm (e x₀.proj, vecCoord e x₀)) = _; rw [hTT]]; exact hxe)
  have hF0 : F x₀ (vecCoord e x₀) = L.ex x₀ := by
    change L.ex (T.symm (e x₀.proj, vecCoord e x₀)) = _; rw [hTT]
  have hmid : inTC (fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) (fun x => e x.proj)
      (fun x => dchart e x.proj) x₀ x =
      inTC (fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) (fun x => vecCoord e x)
      (fun x => dchart e x.proj) x₀ x := by
    simp only [inTC, inTangentCoordinates, ContinuousLinearMap.inCoordinates,
      TangentBundle.continuousLinearMapAt_model_space]
    rfl
  change inTC _ _ _ x₀ x = (inTC _ _ _ x₀ x).comp (inTC _ _ _ x₀ x)
  rw [hmid]
  refine Eq.trans ?_ hcomp
  simp only [inTC, inTangentCoordinates]
  rw [hF0, hFx, hdex]
  rfl

theorem contDiff_complexPart :
    ContDiff ℝ ∞ (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) × (E →L[ℝ] E) =>
      complexPart p.1 p.2.1 p.2.2) := by
  unfold complexPart
  exact ((contDiff_snd.snd).sub (contDiff_snd.fst.clm_comp
    (contDiff_snd.snd.clm_comp contDiff_fst))).const_smul (1 / 2 : ℝ)

/-- **`Γ` is smooth on `O`** (Memoir p. 93): `(p, v) ↦ Γ(ex_p(v), p) : T_p Q → T_{ex(p, v)} Q`,
read in the coordinates of the tangent spaces, is smooth at every point of `O`. -/
theorem contMDiffAt_transport {x₀ : TangentBundle 𝓘(ℝ, E) Q} (hx₀ : x₀ ∈ L.O) :
    ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTC (fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) L.ex
        (fun x => L.transport J x.proj x.2) x₀) x₀ := by
  have hex := contMDiffAt_ex_of_mem L hx₀
  have h0 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTC (fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) (fun x => x.proj)
        (fun x => J.J x.proj) x₀) x₀ :=
    (J.smooth x₀.proj).comp x₀ contMDiff_proj.contMDiffAt
  have h1 : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTC L.ex L.ex (fun x => J.J (L.ex x)) x₀) x₀ := (J.smooth (L.ex x₀)).comp x₀ hex
  have h2 := contMDiffAt_dex L hx₀
  have h3 := (contDiff_complexPart (E := E)).contMDiff.contMDiffAt.comp x₀
    (h0.prodMk_space (h1.prodMk_space h2))
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [eventually_mem_chart (E := E) (continuous_proj'.continuousAt (x := x₀)),
    eventually_mem_chart (E := E) hex.continuousAt] with x hx hxe
  exact inTC_complexPart (N := TangentBundle 𝓘(ℝ, E) Q) (f := fun x => x.proj) (g := L.ex)
    (J₀ := fun x => J.J x.proj) (J₁ := fun x => J.J (L.ex x))
    (T := fun x => L.dex x.proj x.2) hx hxe

/-- `Γ` applied to a smooth family of vectors is a smooth family of vectors: for smooth `x(n) ∈ O`
and smooth `y(n) ∈ T_{π(x(n))} Q`, the map `n ↦ Γ(x(n)) y(n) ∈ T_{ex(x(n))} Q` is smooth. -/
theorem contMDiffAt_transport_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] {I' : ModelWithCorners ℝ F H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {x : N → TangentBundle 𝓘(ℝ, E) Q} {y : N → E} {n₀ : N}
    (hx : ContMDiffAt I' 𝓘(ℝ, E).tangent ∞ x n₀)
    (hy : ContMDiffAt I' 𝓘(ℝ, E).tangent ∞
      (fun n => (⟨(x n).proj, y n⟩ : TangentBundle 𝓘(ℝ, E) Q)) n₀) (hO : x n₀ ∈ L.O) :
    ContMDiffAt I' 𝓘(ℝ, E).tangent ∞
      (fun n => (⟨L.ex (x n), L.transport J (x n).proj (x n).2 (y n)⟩ :
        TangentBundle 𝓘(ℝ, E) Q)) n₀ :=
  ContMDiffAt.clm_apply_of_inCoordinates (F₁ := E) (F₂ := E)
    (E₁ := (TangentSpace 𝓘(ℝ, E) : Q → Type)) (E₂ := (TangentSpace 𝓘(ℝ, E) : Q → Type))
    (b₁ := fun n => (x n).proj) (b₂ := fun n => L.ex (x n)) (v := fun n => y n)
    (ϕ := fun n => L.transport J (x n).proj (x n).2)
    ((contMDiffAt_transport L J hO).comp n₀ hx) hy
    ((contMDiffAt_ex_of_mem L hO).comp n₀ hx)

/-- The vectors `(p, v) ∈ O` for which `Γ(ex_p(v), p)` is invertible. -/
def transportUnits : Set (TangentBundle 𝓘(ℝ, E) Q) :=
  {x | x ∈ L.O ∧ IsUnit (L.transport J x.proj x.2)}

theorem isOpen_transportUnits : IsOpen (transportUnits L J) := by
  rw [isOpen_iff_mem_nhds]
  rintro x₀ ⟨hO, hu⟩
  have hex := (contMDiffAt_ex_of_mem L hO).continuousAt
  set φ : TangentBundle 𝓘(ℝ, E) Q → E →L[ℝ] E := fun x => L.transport J x.proj x.2 with hφ
  have h0 : IsUnit (inTC (fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) L.ex φ x₀ x₀) :=
    (isUnit_inTC_iff (φ := φ) (mem_chart_source E _) (mem_chart_source E _)).2 hu
  have h1 : ∀ᶠ x in 𝓝 x₀,
      IsUnit (inTC (fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj) L.ex φ x₀ x) :=
    (contMDiffAt_transport L J hO).continuousAt.eventually_mem (Units.isOpen.mem_nhds h0)
  filter_upwards [h1, eventually_mem_chart (E := E) (continuous_proj'.continuousAt (x := x₀)),
    eventually_mem_chart (E := E) hex, L.isOpen.mem_nhds hO] with x h1 h2 h3 h4
  exact ⟨h4, (isUnit_inTC_iff (φ := φ) h2 h3).1 h1⟩

theorem zeroAt_mem_transportUnits (q : Q) : zeroAt q ∈ transportUnits L J := by
  refine ⟨L.zero_mem q, ?_⟩
  have h : L.transport J q 0 = ContinuousLinearMap.id ℝ E := L.transport_zero J q
  change IsUnit (L.transport J q 0)
  rw [h]; exact isUnit_one

/-- `Γ⁻¹` is smooth where `Γ` is invertible. -/
theorem contMDiffAt_transport_inverse {x₀ : TangentBundle 𝓘(ℝ, E) Q}
    (hx₀ : x₀ ∈ transportUnits L J) :
    ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTC L.ex (fun x : TangentBundle 𝓘(ℝ, E) Q => x.proj)
        (fun x => Ring.inverse (L.transport J x.proj x.2)) x₀) x₀ := by
  have hex := (contMDiffAt_ex_of_mem L hx₀.1).continuousAt
  obtain ⟨u, hu⟩ := (isUnit_inTC_iff
    (φ := fun x : TangentBundle 𝓘(ℝ, E) Q => L.transport J x.proj x.2)
    (f := fun x => x.proj) (g := L.ex) (x₀ := x₀) (x := x₀)
    (mem_chart_source E _) (mem_chart_source E _)).2 hx₀.2
  have h1 := contDiffAt_ringInverse ℝ (n := ∞) u
  rw [hu] at h1
  refine (h1.contMDiffAt.comp x₀ (contMDiffAt_transport L J hx₀.1)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_mem_chart (E := E) (continuous_proj'.continuousAt (x := x₀)),
    eventually_mem_chart (E := E) hex, (isOpen_transportUnits L J).mem_nhds hx₀] with x h2 h3 h4
  exact inTC_ringInverse (N := TangentBundle 𝓘(ℝ, E) Q) (f := fun x => x.proj) (g := L.ex)
    (φ := fun x => L.transport J x.proj x.2) h2 h3 h4.2

/-- **The complex transport on a closed manifold.** There is a radius `ε` for the local addition
(`ExpRadius`) such that `Γ(ex_p(v), p)` is invertible for all `|v|_g < ε`. -/
theorem exists_expRadius_transport [CompactSpace Q] [T2Space Q] (g : RiemMetric E Q) :
    ∃ ρ : ExpRadius L g, ∀ x, metricNorm g x < ρ.ε → IsUnit (L.transport J x.proj x.2) := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_expRadius L g
  obtain ⟨ε₁, hε₁, h'⟩ := exists_radius g (Ω := transportUnits L J)
    (fun q => (isOpen_transportUnits L J).mem_nhds (zeroAt_mem_transportUnits L J q))
  obtain ⟨ρ, hρ⟩ := h (min ε₀ ε₁) (lt_min hε₀ hε₁) (min_le_left _ _)
  exact ⟨ρ, fun x hx => (h' x (hx.trans_le (hρ ▸ min_le_right _ _))).2⟩

end Transport

/-! ## 3. `Γ` in a chart in which `ex` is affine -/

section Chart

variable (J : AlmostComplexStructure E Q) {ψ : OpenPartialHomeomorph Q E}

/-- An almost complex structure read in a chart: `a ↦ Tψ J Tψ⁻¹` at `ψ⁻¹(a)`. -/
def readJ (ψ : OpenPartialHomeomorph Q E) (a : E) : E →L[ℝ] E :=
  (dchart ψ (ψ.symm a)).comp ((J.J (ψ.symm a)).comp (dchartSymm ψ a))

theorem contDiffAt_readJ (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {a₀ : E}
    (ha₀ : a₀ ∈ ψ.target) : ContDiffAt ℝ ∞ (readJ J ψ) a₀ := by
  have hs := contMDiffAt_symm_of_mem_maximalAtlas hψ ha₀
  have h1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTC (fun a : E => a) ψ.symm (fun a => dchartSymm ψ a) a₀) a₀ :=
    hs.mfderiv_const (m := ∞) (by simp)
  have h2 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTC ψ.symm ψ.symm (fun a => J.J (ψ.symm a)) a₀) a₀ := (J.smooth (ψ.symm a₀)).comp a₀ hs
  have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTC ψ.symm (fun a => ψ (ψ.symm a)) (fun a => dchart ψ (ψ.symm a)) a₀) a₀ :=
    ((contMDiffAt_of_mem_maximalAtlas hψ (ψ.map_target ha₀)).mfderiv_const (m := ∞)
      (by simp)).comp a₀ hs
  refine contMDiffAt_iff_contDiffAt.1 ((h3.clm_comp (h2.clm_comp h1)).congr_of_eventuallyEq ?_)
  filter_upwards [eventually_mem_chart (E := E) hs.continuousAt] with a ha
  have hE : ∀ b c : E, b ∈ (chartAt E c).source := fun b c => by rw [chartAt_self_eq]; trivial
  rw [← inTC_comp (φ := fun a => dchartSymm ψ a) (ψ := fun a => J.J (ψ.symm a)) (hE _ _) ha ha,
    ← inTC_comp (φ := fun a => (J.J (ψ.symm a)).comp (dchartSymm ψ a))
      (ψ := fun a => dchart ψ (ψ.symm a)) (hE _ _) ha (hE _ _)]
  rw [inTC, inTangentCoordinates_model_space]
  rfl

/-- An almost complex structure of `Q` in a chart onto `E`, an almost complex structure of `E`. -/
def chartStructure (ψ : OpenPartialHomeomorph Q E)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (honto : ψ.target = univ) :
    AlmostComplexStructure E E where
  J := readJ J ψ
  sq a := by
    have ha : a ∈ ψ.target := by rw [honto]; trivial
    ext v
    have h1 : dchartSymm ψ a (dchart ψ (ψ.symm a) (J.J (ψ.symm a) (dchartSymm ψ a v))) =
        J.J (ψ.symm a) (dchartSymm ψ a v) := by
      have := dchartSymm_dchart hψ (ψ.map_target ha) (J.J (ψ.symm a) (dchartSymm ψ a v))
      rwa [ψ.right_inv ha] at this
    have h2 := congrArg (fun A : E →L[ℝ] E => A (dchartSymm ψ a v)) (J.sq (ψ.symm a))
    simp only [ContinuousLinearMap.comp_apply] at h2
    simp only [readJ, ContinuousLinearMap.comp_apply]
    rw [h1, h2]
    simp [dchart_dchartSymm hψ ha]
  smooth a₀ := by
    rw [inTangentCoordinates_model_space]
    exact (contDiffAt_readJ J hψ (by rw [honto]; trivial)).contMDiffAt

variable (L : LocalAddition E Q)

/-- Where `ex_p` is the addition of the chart `ψ`, `d(ex_p)(v) = Tψ(ex(p, v))⁻¹ Tψ(p)`. -/
theorem dex_of_chartAdd (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (honto : ψ.target = univ)
    {p : Q} {v : E} (h : ∀ᶠ w in 𝓝 v, L.ex ⟨p, w⟩ = chartAdd ψ ⟨p, w⟩) :
    L.dex p v = (dchartSymm ψ (ψ (L.ex ⟨p, v⟩))).comp (dchart ψ p) := by
  have ht : ψ p + dchart ψ p v ∈ ψ.target := by rw [honto]; trivial
  have h0 : ψ (L.ex ⟨p, v⟩) = ψ p + dchart ψ p v := by
    rw [h.self_of_nhds]; exact ψ.right_inv ht
  let A : E →L[ℝ] E := dchart ψ p
  have h1 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun w : E => ψ p + A w) v A :=
    (A.hasFDerivAt.const_add (ψ p)).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ.symm (ψ p + A v)
      (dchartSymm ψ (ψ p + A v) : E →L[ℝ] E) :=
    ((mdifferentiable_of_mem hψ).mdifferentiableAt_symm ht).hasMFDerivAt
  have h3 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) ((ψ.symm : E → Q) ∘ fun w : E => ψ p + A w) v
      (((dchartSymm ψ (ψ p + A v) : E →L[ℝ] E).comp A : E →L[ℝ] E)) :=
    HasMFDerivAt.comp v h2 h1
  have h4 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (fun w : E => L.ex ⟨p, w⟩) v
      (((dchartSymm ψ (ψ p + A v) : E →L[ℝ] E).comp A : E →L[ℝ] E)) :=
    h3.congr_of_eventuallyEq h
  rw [h0]
  exact h4.mfderiv

/-- For a local addition affine in `ψ` (Memoir p. 52), `ex_p` is the addition of the chart near
every `v` with `|Tψ(p) v| < 2`, `p ∈ R₂`; this is the hypothesis of the statements below. -/
theorem eventually_eq_chartAdd (hL : L.IsAffineIn ψ) {p : Q} (hp : p ∈ ψ.source)
    (hp2 : ‖ψ p‖ < 2) {v : E} (hv : ‖dchart ψ p v‖ < 2) :
    ∀ᶠ w in 𝓝 v, L.ex ⟨p, w⟩ = chartAdd ψ ⟨p, w⟩ := by
  filter_upwards [(dchart ψ p).continuous.norm.continuousAt.eventually_lt continuousAt_const hv]
    with w hw
  obtain ⟨h1, h2⟩ := ex_of_isAffineIn hL hp hp2 hw.le
  change _ = ψ.symm (ψ p + dchart ψ p w)
  rw [← h2, ψ.left_inv h1]

/-- **`Γ` in the chart** (Memoir (4.17), p. 114): where `ex_p` is the addition of the chart `ψ`,
`Tψ Γ(q, p) Tψ⁻¹ = ½ (1 - J_ψ(ψ q) J_ψ(ψ p))` with `q = ex(p, v)` and `J_ψ` the structure `J` read
in the chart, i.e. it is `gammaFlat` of `J_ψ`. -/
theorem transport_in_chart (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (honto : ψ.target = univ) {p : Q} (hp : p ∈ ψ.source) {v : E}
    (h : ∀ᶠ w in 𝓝 v, L.ex ⟨p, w⟩ = chartAdd ψ ⟨p, w⟩) :
    (dchart ψ (L.ex ⟨p, v⟩)).comp ((L.transport J p v).comp (dchartSymm ψ (ψ p))) =
      gammaFlat (chartStructure J ψ hψ honto) (ψ (L.ex ⟨p, v⟩)) (ψ p) := by
  have hq : L.ex ⟨p, v⟩ ∈ ψ.source := by
    rw [h.self_of_nhds]; exact ψ.map_target (by rw [honto]; trivial)
  have hT := dex_of_chartAdd L hψ honto h
  set q := L.ex ⟨p, v⟩ with hqdef
  ext b
  have h1 : dchart ψ p (dchartSymm ψ (ψ p) b) = b := dchart_dchartSymm' hψ hp b
  have h2 : ∀ c, dchart ψ q (dchartSymm ψ (ψ q) c) = c := dchart_dchartSymm' hψ hq
  have h3 : L.transport J p v = complexPart (J.J p) (J.J q) (L.dex p v) := rfl
  rw [h3, hT]
  simp only [gammaFlat, chartStructure, readJ, complexPart, ContinuousLinearMap.comp_apply,
    smul_apply, sub_apply, ContinuousLinearMap.id_apply, map_smul, map_sub, h1, h2,
    ψ.left_inv hp, ψ.left_inv hq]

/-- **`Γ` is constant in the chart when `J` is.** If `J` read in the chart `ψ` has the same value at
`p` and at `q = ex(p, v)`, then `Tψ(q) Γ(q, p) = Tψ(p)`: in the chart `Γ(q, p)` is the identity. -/
theorem dchart_transport_of_readJ_eq (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (honto : ψ.target = univ) {p : Q} (hp : p ∈ ψ.source) {v : E}
    (h : ∀ᶠ w in 𝓝 v, L.ex ⟨p, w⟩ = chartAdd ψ ⟨p, w⟩)
    (hJ : readJ J ψ (ψ (L.ex ⟨p, v⟩)) = readJ J ψ (ψ p)) :
    (dchart ψ (L.ex ⟨p, v⟩)).comp (L.transport J p v) = dchart ψ p := by
  have h1 := transport_in_chart J L hψ honto hp h
  have h2 : gammaFlat (chartStructure J ψ hψ honto) (ψ (L.ex ⟨p, v⟩)) (ψ p) =
      ContinuousLinearMap.id ℝ E := by
    rw [← gammaFlat_self (chartStructure J ψ hψ honto) (ψ p)]
    unfold gammaFlat
    rw [show (chartStructure J ψ hψ honto).J (ψ (L.ex ⟨p, v⟩)) =
      (chartStructure J ψ hψ honto).J (ψ p) from hJ]
  rw [h2] at h1
  ext b
  have h3 := congrArg (fun A : E →L[ℝ] E => A (dchart ψ p b)) h1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h3
  rwa [dchartSymm_dchart hψ hp] at h3

/-- In a chart in which `J` is constant, `Γ(ex(p, v), p) = Tψ(ex(p, v))⁻¹ Tψ(p)`, so it is
invertible. -/
theorem isUnit_transport_of_readJ_eq (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (honto : ψ.target = univ) {p : Q} (hp : p ∈ ψ.source) {v : E}
    (h : ∀ᶠ w in 𝓝 v, L.ex ⟨p, w⟩ = chartAdd ψ ⟨p, w⟩)
    (hJ : readJ J ψ (ψ (L.ex ⟨p, v⟩)) = readJ J ψ (ψ p)) : IsUnit (L.transport J p v) := by
  have hq : L.ex ⟨p, v⟩ ∈ ψ.source := by
    rw [h.self_of_nhds]; exact ψ.map_target (by rw [honto]; trivial)
  have h1 := dchart_transport_of_readJ_eq J L hψ honto hp h hJ
  have hu : ∀ {q : Q}, q ∈ ψ.source → IsUnit (dchart ψ q) := fun {q} hq =>
    ⟨⟨dchart ψ q, dchartSymm ψ (ψ q),
      by ext b; exact dchart_dchartSymm' hψ hq b, by ext b; exact dchartSymm_dchart hψ hq b⟩, rfl⟩
  obtain ⟨a, ha⟩ := hu hq
  rw [← Units.isUnit_units_mul a, ha]
  change IsUnit ((dchart ψ (L.ex ⟨p, v⟩)).comp (L.transport J p v))
  rw [h1]; exact hu hp

end Chart

/-! ## 4. The two-point form `Γ(q, p)` -/

section TwoPoint

variable {L : LocalAddition E Q} {g : RiemMetric E Q} (ρ : ExpRadius L g)
  (J : AlmostComplexStructure E Q)

/-- **`Γ(q, p) : (T_p Q, J(p)) → (T_q Q, J(q))`** for close points, with the pair written `(p, q)`:
the transport along `t ↦ ex(p, t v)`, where `q = ex(p, v)`. -/
def pairTransport (y : Q × Q) : E →L[ℝ] E := L.transport J (ρ.log y).proj (ρ.log y).2

theorem pairTransport_ex {x : TangentBundle 𝓘(ℝ, E) Q} (hx : metricNorm g x < ρ.ε) :
    pairTransport ρ J (x.proj, L.ex x) = L.transport J x.proj x.2 := by
  rw [pairTransport, ρ.log_ex hx]

theorem pairTransport_comp_J {y : Q × Q} (hy : y ∈ ρ.pair.target) :
    (pairTransport ρ J y).comp (J.J y.1) = (J.J y.2).comp (pairTransport ρ J y) := by
  have h := L.transport_comp_J J (ρ.log y).proj (ρ.log y).2
  have h0 : L.transport J (ρ.log y).proj (ρ.log y).2 = pairTransport ρ J y := rfl
  rw [h0] at h
  have h1 : L.ex ⟨(ρ.log y).proj, (ρ.log y).2⟩ = y.2 := ρ.ex_log hy
  rw [h1, ρ.log_proj hy] at h
  exact h

theorem pairTransport_self (q : Q) : pairTransport ρ J (q, q) = ContinuousLinearMap.id ℝ E := by
  rw [pairTransport, ρ.log_self]
  exact L.transport_zero J q

/-- The two-point transport is smooth near the diagonal. -/
theorem contMDiffAt_pairTransport {y₀ : Q × Q} (hy₀ : y₀ ∈ ρ.pair.target) :
    ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, E)) 𝓘(ℝ, E →L[ℝ] E) ∞
      (inTC (fun y : Q × Q => y.1) (fun y => y.2) (pairTransport ρ J) y₀) y₀ := by
  have h := (contMDiffAt_transport L J (ρ.subset _ (ρ.metricNorm_log hy₀))).comp y₀
    (ρ.contMDiffAt_log hy₀)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [ρ.pair.open_target.mem_nhds hy₀] with y hy
  have h0 : L.transport J (ρ.log y).proj (ρ.log y).2 = pairTransport ρ J y := rfl
  simp only [comp_apply, inTC, inTangentCoordinates]
  rw [h0, ρ.log_proj hy, ρ.log_proj hy₀, ρ.ex_log hy, ρ.ex_log hy₀]

end TwoPoint

end GWMemoir.General
