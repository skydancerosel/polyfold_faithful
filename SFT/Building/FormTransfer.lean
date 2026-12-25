import SFT.Building.FormsAlong

/-!
# Forms under local isomorphisms of surfaces, and under a change of the complex structure

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 11.1 and 11.2; blueprint for the stable buildings, 14.1 and 14.4.

The forms are the `(0,1)`-forms of class `(ℓ + m, w_m)` with values in a complex vector space `(F, J₀)`, `EndBundle.forms` for a constant bundle.

* **`NodedSurface.IsHolCover π U`**: `π : X → X'` is a holomorphic local diffeomorphism on the open set `U`, and `π(U) = X'`; `exists_pull_chart`, `hloc_comp`.
* **`IsHolCover.push_forms`**: a form on `X` whose values on `U` agree with those of `η` under `T π` gives a form `η` on `X'` of the same class.
* **`IsHolCover.pull_forms`**: `b · π^* η`, with a cut-off function `b` with support in `U`, is a form on `X` of the same class.
* `IsHolCover.exists_push`: `η` exists if the values of the form agree at the points with the same image.
* **`shift_forms`**, **`exists_shift_forms`**: `ξ ↦ ξ ∘ χ`, `χ = ½ (id - j κ)`, is a bijection from the forms for `j` to the forms for `κ`, on every level.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-! ## 1. Local isomorphisms -/

section Cover

variable {X X' : NodedSurface}

/-- The differential of a map of surfaces. -/
def tm (X X' : NodedSurface) (π : X.S → X'.S) (y : X.S) : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) π y

/-- **A holomorphic local diffeomorphism `π` on an open set `U` with `π(U) = X'`.** -/
structure NodedSurface.IsHolCover (π : X.S → X'.S) (U : Set X.S) : Prop where
  isOpen : IsOpen U
  loc : ∀ y ∈ U, ∃ e : OpenPartialHomeomorph X.S X'.S, y ∈ e.source ∧ (e : X.S → X'.S) = π
  diff : ∀ y ∈ U, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) π y
  holo : ∀ y ∈ U, ∀ v, tm X X' π y (X.j.J y v) = X'.j.J (π y) (tm X X' π y v)
  surj : ∀ ζ, ∃ y ∈ U, π y = ζ

namespace NodedSurface.IsHolCover

variable {π : X.S → X'.S} {U : Set X.S} (h : NodedSurface.IsHolCover (X := X) (X' := X') π U)
include h

/-- A smaller open set with the same image. -/
theorem mono {U' : Set X.S} (hU : U' ⊆ U) (ho : IsOpen U') (hs : ∀ ζ, ∃ y ∈ U', π y = ζ) : NodedSurface.IsHolCover (X := X) (X' := X') π U' :=
  ⟨ho, fun y hy => h.loc y (hU hy), fun y hy => h.diff y (hU hy), fun y hy => h.holo y (hU hy), hs⟩

/-- **A holomorphic coordinate of `X'` at `π(y)` pulled back to `y`.** -/
theorem exists_pull_chart {y : X.S} (hy : y ∈ U) {φ' : OpenPartialHomeomorph X'.S ℂ} (hφ' : X'.IsHolChart φ' (π y)) :
    ∃ φ : OpenPartialHomeomorph X.S ℂ, X.IsHolChart φ y ∧ φ.source ⊆ U ∧ (∀ z ∈ φ.source, π z ∈ φ'.source ∧ φ z = φ' (π z)) ∧
      (∀ w ∈ φ.target, w ∈ φ'.target ∧ π (φ.symm w) = φ'.symm w) ∧ ∀ z ∈ φ.source, ∀ c, tm X X' π z (X.vec φ z c) = X'.vec φ' (π z) c := by
  obtain ⟨e, he, heq⟩ := h.loc y hy
  let φ : OpenPartialHomeomorph X.S ℂ := (e.restrOpen U h.isOpen) ≫ₕ φ'
  have hsrc : ∀ z, z ∈ φ.source ↔ (z ∈ e.source ∧ z ∈ U) ∧ π z ∈ φ'.source := fun z => by
    change z ∈ (e.source ∩ U) ∩ e ⁻¹' φ'.source ↔ _
    rw [heq]; rfl
  have hval : ∀ z, φ z = φ' (π z) := fun z => congrArg φ' (congrFun heq z)
  have hdφ : ∀ z ∈ φ.source, HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ z (X'.dφ φ' (π z) ∘L tm X X' π z) := fun z hz => by
    obtain ⟨⟨h1, h2⟩, h3⟩ := (hsrc z).1 hz
    have h4 := (hφ'.hasMFDerivAt h3).comp z (h.diff z h2).hasMFDerivAt
    exact h4.congr_of_eventuallyEq (Eventually.of_forall hval)
  have hd : ∀ z ∈ φ.source, X.dφ φ z = X'.dφ φ' (π z) ∘L tm X X' π z := fun z hz => (hdφ z hz).mfderiv
  have hhol : X.IsHolChart φ y := by
    refine ⟨(hsrc y).2 ⟨⟨he, hy⟩, hφ'.1⟩, (hval y).trans hφ'.2.1, fun z hz => ⟨(hdφ z hz).mdifferentiableAt, fun v => ?_⟩⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := (hsrc z).1 hz
    change X.dφ φ z (X.j.J z v) = Complex.I * X.dφ φ z v
    rw [hd z hz, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h.holo z h2]
    exact (hφ'.2.2 _ h3).2 _
  refine ⟨φ, hhol, fun z hz => ((hsrc z).1 hz).1.2, fun z hz => ⟨((hsrc z).1 hz).2, hval z⟩, fun w hw => ?_, fun z hz c => ?_⟩
  · have h1 := φ.map_target hw
    have h2 := φ.right_inv hw
    rw [hval] at h2
    exact ⟨h2 ▸ φ'.map_source ((hsrc _).1 h1).2, by rw [← h2, φ'.left_inv ((hsrc _).1 h1).2, h2]⟩
  · have h1 := hhol.dφ_vec hz c
    rw [hd z hz, ContinuousLinearMap.comp_apply] at h1
    rw [← h1, hφ'.vec_dφ ((hsrc z).1 hz).2, h1]

/-- The differential of `π` is bijective on `U`. -/
theorem tm_bijective {y : X.S} (hy : y ∈ U) : Bijective (tm X X' π y) := by
  obtain ⟨φ', hφ'⟩ := X'.exists_isHolChart (π y)
  obtain ⟨φ, h1, -, -, -, h5⟩ := h.exists_pull_chart hy hφ'
  constructor
  · intro v v' hv
    rw [← h1.vec_dφ h1.1 v, ← h1.vec_dφ h1.1 v', h5 y h1.1, h5 y h1.1] at hv
    have h6 := congrArg (X'.dφ φ' (π y)) hv
    rw [hφ'.dφ_vec hφ'.1, hφ'.dφ_vec hφ'.1] at h6
    rw [← h1.vec_dφ h1.1 v, h6, h1.vec_dφ h1.1]
  · intro v
    exact ⟨X.vec φ y (X'.dφ φ' (π y) v), by rw [h5 y h1.1, hφ'.vec_dφ hφ'.1]⟩

/-- The class `H^k_loc` under `π`. -/
theorem hloc_comp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {f : X'.S → F} {y : X.S} (hy : y ∈ U) :
    SobInvHloc k f (π y) ↔ SobInvHloc k (fun z => f (π z)) y := by
  obtain ⟨φ', hφ'⟩ := X'.exists_isHolChart (π y)
  obtain ⟨φ, h1, -, h3, h4, -⟩ := h.exists_pull_chart hy hφ'
  rw [NodedSurface.hloc_iff_chart hφ' hφ'.1, NodedSurface.hloc_iff_chart h1 h1.1, (h3 y h1.1).2]
  have h5 : (f ∘ φ'.symm) =ᶠ[𝓝 (φ' (π y))] (fun z => f (π z)) ∘ φ.symm := by
    filter_upwards [φ.open_target.mem_nhds ((h3 y h1.1).2 ▸ φ.map_source h1.1)] with w hw
    exact congrArg f (h4 w hw).2.symm
  exact ⟨fun h => SobInvAt.congr h h5, fun h => SobInvAt.congr h h5.symm⟩

variable {W : EndSystem X} {W' : EndSystem X'} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {ℓ m : ℕ}
  (hp : ∀ y ∈ U, π y ∈ W'.pts ↔ y ∈ W.pts) (hw : ∀ y ∈ U, y ∈ W.pts → W'.w m (π y) = W.w m y) {ξ : X.S → E2 →L[ℝ] F} {η : X'.S → E2 →L[ℝ] F}
include hp hw

/-- **Forms on `X'` from forms on `X`.** -/
theorem push_forms (hξ : ξ ∈ (EndSystem.EndBundle.const W J₀ hJ).forms ℓ m) (hη : ∀ y ∈ U, ∀ v, η (π y) (tm X X' π y v) = ξ y v) (hη0 : ∀ ζ ∈ W'.pts, η ζ = 0) :
    η ∈ (EndSystem.EndBundle.const W' J₀ hJ).forms ℓ m := by
  refine ⟨⟨fun ζ hζ v => ?_, hη0⟩, fun ζ hζ => ?_, fun ζ hζ => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := h.surj ζ
    obtain ⟨φ', hφ'⟩ := X'.exists_isHolChart (π y)
    obtain ⟨φ, h1, -, h3, -, h5⟩ := h.exists_pull_chart hy hφ'
    have h6 : v = tm X X' π y (X.vec φ y (X'.dφ φ' (π y) v)) := by rw [h5 y h1.1, hφ'.vec_dφ hφ'.1]
    rw [h6, ← h.holo y hy, hη y hy, hη y hy]
    exact hξ.1.anti y (fun hyp => hζ ((hp y hy).2 hyp)) _
  · obtain ⟨y, hy, rfl⟩ := h.surj ζ
    have hyp := (hp y hy).1 hζ
    obtain ⟨φ', hφ'⟩ := X'.exists_isHolChart (π y)
    obtain ⟨φ, h1, h2, h3, h4, h5⟩ := h.exists_pull_chart hy hφ'
    refine ⟨φ', hφ', ?_⟩
    rw [hw y hy hyp]
    obtain ⟨s, hs⟩ := h1.exists_polar_nhds (φ.open_source.mem_nhds h1.1)
    refine (EndSystem.EndBundle.forms_end hξ hyp h1).congr (s₁ := s) fun p hpp => ?_
    obtain ⟨h6, h7⟩ := hs p hpp
    have h8 : X'.polar φ' p = π (X.polar φ p) := (h4 _ h6).2.symm
    rw [h8, NodedSurface.ds, NodedSurface.ds, ← (h3 _ h7).2, ← h5 _ h7, hη _ (h2 h7)]
  · obtain ⟨y, hy, rfl⟩ := h.surj ζ
    have hyp : y ∉ W.pts := fun hyp => hζ ((hp y hy).2 hyp)
    obtain ⟨φ', hφ'⟩ := X'.exists_isHolChart (π y)
    obtain ⟨φ, h1, h2, h3, h4, h5⟩ := h.exists_pull_chart hy hφ'
    refine ⟨φ', hφ', (h.hloc_comp hy).2 (NodedSurface.hloc_congr (EndSystem.EndBundle.forms_hloc hξ hyp h1 h1.1 (c := fun _ => 1)
      (Eventually.of_forall fun _ => contMDiffAt_const)) ?_)⟩
    filter_upwards [φ.open_source.mem_nhds h1.1] with z hz
    rw [← h5 z hz, hη z (h2 hz)]

/-- **Forms on `X` from forms on `X'`**, with a cut-off function `b`. -/
theorem pull_forms (hη : η ∈ (EndSystem.EndBundle.const W' J₀ hJ).forms ℓ m) {b : X.S → ℝ} (hb : ∀ y ∈ U, ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ b y)
    (hb1 : ∀ x ∈ W.pts, x ∈ U → ∀ᶠ y in 𝓝 x, b y = 1) (hξ : ∀ y ∈ U, y ∉ W.pts → ∀ v, ξ y v = b y • η (π y) (tm X X' π y v)) (hξ0 : ∀ y ∈ W.pts, ξ y = 0)
    (hξU : ∀ y ∉ U, ∀ᶠ z in 𝓝 y, ξ z = 0) : ξ ∈ (EndSystem.EndBundle.const W J₀ hJ).forms ℓ m := by
  refine ⟨⟨fun y hy v => ?_, hξ0⟩, fun y hyp => ?_, fun y hyp => ?_⟩
  · by_cases hyU : y ∈ U
    · rw [hξ y hyU hy, hξ y hyU hy, h.holo y hyU, hη.1.anti _ (fun h' => hy ((hp y hyU).1 h')), smul_neg]
      exact congrArg Neg.neg (map_smul J₀ _ _).symm
    · rw [(hξU y hyU).self_of_nhds]
      exact (neg_eq_zero.2 (map_zero J₀)).symm
  · by_cases hyU : y ∈ U
    · obtain ⟨φ', hφ'⟩ := X'.exists_isHolChart (π y)
      obtain ⟨φ, h1, h2, h3, h4, h5⟩ := h.exists_pull_chart hyU hφ'
      refine ⟨φ, h1, ?_⟩
      rw [← hw y hyU hyp]
      have h9 : ∀ᶠ z in 𝓝[≠] y, z ∉ W.pts ∧ b z = 1 ∧ z ∈ φ.source := (EndSystem.eventually_ne_notMem (W := W) y).and
        (nhdsWithin_le_nhds ((hb1 y hyp hyU).and (φ.open_source.mem_nhds h1.1)))
      obtain ⟨s, hs⟩ := h1.exists_polar_mem h9
      refine (EndSystem.EndBundle.forms_end hη ((hp y hyU).2 hyp) hφ').congr (s₁ := s) fun p hpp => ?_
      obtain ⟨h6, h10, h11, h7⟩ := hs p hpp
      have h8 : X'.polar φ' p = π (X.polar φ p) := (h4 _ h6).2.symm
      rw [hξ _ (h2 h7) h10, h11, one_smul, h8, NodedSurface.ds, NodedSurface.ds, ← (h3 _ h7).2, ← h5 _ h7]
    · obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
      refine ⟨φ, hφ, ?_⟩
      obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (hξU y hyU)
      have h1 := EndClass.const (F := F) (k := ℓ + m) (W.w_pos m y).le 0
      rw [EndClass] at h1
      refine h1.congr (s₁ := s) fun p hpp => ?_
      rw [(hs p hpp).2]; simp
  · obtain ⟨φ₀, hφ₀⟩ := X.exists_isHolChart y
    by_cases hyU : y ∈ U
    · obtain ⟨φ', hφ'⟩ := X'.exists_isHolChart (π y)
      obtain ⟨φ, h1, h2, h3, h4, h5⟩ := h.exists_pull_chart hyU hφ'
      have h6 := (h.hloc_comp hyU).1 (EndSystem.EndBundle.forms_hloc hη (fun h' => hyp ((hp y hyU).1 h')) hφ' hφ'.1 (c := fun _ => 1)
        (Eventually.of_forall fun _ => contMDiffAt_const))
      refine ⟨φ, h1, NodedSurface.hloc_congr (NodedSurface.hloc_smul h6 (χ := b) ?_) ?_⟩
      · filter_upwards [h.isOpen.mem_nhds hyU] with z hz using hb z hz
      · filter_upwards [φ.open_source.mem_nhds h1.1, EndSystem.eventually_notMem hyp] with z hz hzp
        rw [hξ z (h2 hz) hzp, h5 z hz]
    · refine ⟨φ₀, hφ₀, NodedSurface.hloc_congr (NodedSurface.hloc_const (0 : F)) ?_⟩
      filter_upwards [hξU y hyU] with z hz
      rw [hz]; rfl

omit hp hw in
/-- The form on `X'` exists if the values agree at the points with the same image. -/
theorem exists_push {ξ : X.S → E2 →L[ℝ] F} (hξ : ∀ y ∈ U, ∀ y' ∈ U, π y = π y' → ∀ v v', tm X X' π y v = tm X X' π y' v' → ξ y v = ξ y' v') :
    ∃ η : X'.S → E2 →L[ℝ] F, ∀ y ∈ U, ∀ v, η (π y) (tm X X' π y v) = ξ y v := by
  have hs : ∀ y ∈ U, ∃ g : E2 →L[ℝ] E2, ∀ v, tm X X' π y (g v) = v := fun y hy => by
    obtain ⟨φ', hφ'⟩ := X'.exists_isHolChart (π y)
    obtain ⟨φ, h1, -, -, -, h5⟩ := h.exists_pull_chart hy hφ'
    exact ⟨X.vec φ y ∘L X'.dφ φ' (π y), fun v => by rw [ContinuousLinearMap.comp_apply, h5 y h1.1, hφ'.vec_dφ hφ'.1]⟩
  choose rep hrep hrep' using h.surj
  refine ⟨fun ζ => ξ (rep ζ) ∘L (hs _ (hrep ζ)).choose, fun y hy v => ?_⟩
  exact hξ _ (hrep _) y hy (hrep' _) _ v ((hs _ (hrep (π y))).choose_spec _)

end NodedSurface.IsHolCover

end Cover

/-! ## 2. Change of the complex structure -/

section Shift

variable {X : NodedSurface} {W : EndSystem X} {κ : AlmostComplexStructure E2 X.S} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {ℓ m : ℕ}

/-- **`ξ ↦ ξ ∘ χ`, `χ = ½ (id - j κ)`, carries the forms for `j` to the forms for `κ`**, on every level, if `κ = j` near the points of `W`. -/
theorem shift_forms (hκ : ∀ x ∈ W.pts, ∀ᶠ z in 𝓝 x, κ.J z = X.j.J z) {ξ : X.S → E2 →L[ℝ] F} (hξ : ξ ∈ (EndSystem.EndBundle.const W J₀ hJ).forms ℓ m) :
    (fun y => ξ y ∘L shiftJ X.j κ y) ∈ (EndSystem.EndBundle.const (W.withJ κ) J₀ hJ).forms ℓ m := by
  refine ⟨⟨fun (y : X.S) hy v => ?_, fun (y : X.S) hy => ?_⟩, fun (x : X.S) (hx : x ∈ W.pts) => ?_, fun (y : X.S) (hy : y ∉ W.pts) => ?_⟩
  · change ξ y (shiftJ X.j κ y (κ.J y v)) = -J₀ (ξ y (shiftJ X.j κ y v))
    rw [shiftJ_comp]; exact hξ.1.anti y hy _
  · rw [hξ.1.zero y hy, ContinuousLinearMap.zero_comp]
  · obtain ⟨φ', hφ'⟩ := (X.withJ κ).exists_isHolChart x
    refine ⟨φ', hφ', ?_⟩
    obtain ⟨φ, h1, h2, h3⟩ := exists_restr_holChart (κ₂ := X.j) hφ' (hκ x hx)
    have hφ : X.IsHolChart φ x := h1
    obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (hκ x hx)
    refine (EndSystem.EndBundle.forms_end hξ hx hφ).congr (s₁ := s) fun p hp => ?_
    have h4 : X.polar φ p = X.polar φ' p := congrFun h2 _
    have h6 := (hs p hp).2
    rw [h4] at h6
    change _ = ξ (X.polar φ' p) (shiftJ X.j κ (X.polar φ' p) (X.ds φ' (X.polar φ' p)))
    rw [shiftJ_eq_id h6, h4, ds_congr h2 h3]
  · obtain ⟨φ', hφ'⟩ := (X.withJ κ).exists_isHolChart y
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
    have hn : ∀ᶠ z in 𝓝 y, z ∈ φ.source ∧ z ∈ φ'.source := Filter.Eventually.and (φ.open_source.mem_nhds hφ.1) (φ'.open_source.mem_nhds hφ'.1)
    refine ⟨φ', hφ', NodedSurface.hloc_congr (X := X) (EndSystem.EndBundle.forms_hloc hξ hy hφ hφ.1 (c := fun z => chiFactor κ φ φ' z)
      (hn.mono fun z hz => chiFactor_smooth hφ hφ' hz.1 hz.2)) ?_⟩
    filter_upwards [hn] with z hz
    change _ = ξ z (shiftJ X.j κ z (X.vec φ' z 1))
    rw [shiftJ_vec hφ hφ' hz.1 hz.2, mul_one]

/-- Every form for `κ` arises in this way, if `χ` is injective. -/
theorem exists_shift_forms (hκ : ∀ x ∈ W.pts, ∀ᶠ z in 𝓝 x, κ.J z = X.j.J z) (hi : ∀ y, Injective (shiftJ X.j κ y)) {ξ' : X.S → E2 →L[ℝ] F}
    (hξ' : ξ' ∈ (EndSystem.EndBundle.const (W.withJ κ) J₀ hJ).forms ℓ m) :
    ∃ ξ ∈ (EndSystem.EndBundle.const W J₀ hJ).forms ℓ m, (fun y => ξ y ∘L shiftJ X.j κ y) = ξ' := by
  have hinv : ∀ y, ∃ g : E2 →L[ℝ] E2, (∀ v, g (shiftJ X.j κ y v) = v) ∧ ∀ v, shiftJ X.j κ y (g v) = v := fun y => by
    let L := LinearEquiv.ofInjectiveEndo (shiftJ X.j κ y : E2 →ₗ[ℝ] E2) (hi y)
    exact ⟨LinearMap.toContinuousLinearMap (L.symm : E2 →ₗ[ℝ] E2), fun v => L.symm_apply_apply v, fun v => L.apply_symm_apply v⟩
  choose g hg hg' using hinv
  refine ⟨fun y => ξ' y ∘L g y, ⟨⟨fun y hy v => ?_, fun y hy => ?_⟩, fun x hx => ?_, fun y hy => ?_⟩,
    funext fun y => ContinuousLinearMap.ext fun v => congrArg (ξ' y) (hg y v)⟩
  · have h1 : g y (X.j.J y v) = κ.J y (g y v) := hi y (by rw [hg', shiftJ_comp, hg'])
    change ξ' y (g y (X.j.J y v)) = -J₀ (ξ' y (g y v))
    rw [h1]; exact hξ'.1.anti y hy _
  · rw [hξ'.1.zero y hy, ContinuousLinearMap.zero_comp]
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    refine ⟨φ, hφ, ?_⟩
    obtain ⟨φ', hφ', h2, h3⟩ := exists_restr_holChart (X := X) (κ₁ := X.j) (κ₂ := κ) hφ ((hκ x hx).mono fun _ h => h.symm)
    obtain ⟨s, hs⟩ := hφ.exists_polar_nhds (hκ x hx)
    refine (EndSystem.EndBundle.forms_end hξ' hx hφ').congr (s₁ := s) fun p hp => ?_
    have h4 : X.polar φ' p = X.polar φ p := congrFun h2 _
    change ξ' (X.polar φ' p) (X.ds φ' (X.polar φ' p)) = ξ' (X.polar φ p) (g _ (X.ds φ (X.polar φ p)))
    rw [h4, ds_congr h2 h3]
    have h6 := hg (X.polar φ p) (X.ds φ (X.polar φ p))
    rw [shiftJ_eq_id (hs p hp).2] at h6
    rw [h6]
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart y
    obtain ⟨φ', hφ'⟩ := (X.withJ κ).exists_isHolChart y
    have hn : ∀ᶠ z in 𝓝 y, z ∈ φ.source ∧ z ∈ φ'.source := Filter.Eventually.and (φ.open_source.mem_nhds hφ.1) (φ'.open_source.mem_nhds hφ'.1)
    have h0 : ∀ z, z ∈ φ.source ∧ z ∈ φ'.source → chiFactor κ φ φ' z ≠ 0 := fun z hz => chiFactor_ne_zero hφ hφ' hz.1 hz.2 (hi z)
    refine ⟨φ, hφ, NodedSurface.hloc_congr (X := X) (EndSystem.EndBundle.forms_hloc hξ' hy hφ' hφ'.1 (c := fun z => (chiFactor κ φ φ' z)⁻¹) (hn.mono fun z hz =>
      (contDiffAt_inv ℝ (h0 z hz)).contMDiffAt.comp z (chiFactor_smooth hφ hφ' hz.1 hz.2))) ?_⟩
    filter_upwards [hn] with z hz
    change ξ' z (X.vec φ' z (chiFactor κ φ φ' z)⁻¹) = ξ' z (g z (X.vec φ z 1))
    congr 1
    refine hi z ?_
    rw [hg', shiftJ_vec hφ hφ' hz.1 hz.2, mul_inv_cancel₀ (h0 z hz)]

end Shift

end SFT
