import SFT.Building.Stack

/-!
# Removing trivial cylinders, 6: the angle along an orbit cylinder

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 and 3.2.

A sphere with two punctures `z, z'` has coordinates `φ` at `z` and `φ' = 1/φ` at `z'`, unique up to a factor. The rays `t = const` give a correspondence of the decorations at `z'` and at `z`. If the map is an orbit cylinder `(T s + c, γ(k t))` in such
coordinates, then the limits along corresponding rays agree. So the angles at the two interface pairs of a trivial cylinder which is removed can be composed.

* `NodedSurface.IsCylCoord`, `exists_cylCoord`, **`IsCylCoord.change`**: the coordinates and their uniqueness.
* `NodedSurface.isAngle_iff_chart`: angles in charts, `dφ(v) · dχ(w) ∈ ℝ_{>0} c`.
* `NodedSurface.cylAngle`, **`IsAngle.comp`**: the correspondence, and the composed angle.
* `BuildingData.IsOrbitCyl`, **`IsOrbitCyl.isDirLimit_iff`**: orbit cylinders, and the limits along corresponding rays.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

namespace NodedSurface

variable {X : NodedSurface} {x y z z' : X.S}

/-! ## 1. Coordinates on a sphere with two punctures -/

/-- **Coordinates on a sphere with two punctures**: `φ(z) = 0`, `φ'(z') = 0`, both charts have the image `ℂ`, and `φ' = 1/φ`. -/
structure IsCylCoord (X : NodedSurface) (z z' : X.S) (φ φ' : OpenPartialHomeomorph X.S ℂ) : Prop where
  pos : X.IsHolChart φ z
  neg : X.IsHolChart φ' z'
  target : φ.target = univ
  target' : φ'.target = univ
  source : φ.source = connectedComponent z \ {z'}
  inv : ∀ w : ℂ, w ≠ 0 → φ'.symm w = φ.symm w⁻¹

/-- **Every sphere with two points has such coordinates.** -/
theorem exists_cylCoord (hs : SimplyConnectedSpace (connectedComponent z)) (hz' : z' ∈ connectedComponent z) (hne : z ≠ z') : ∃ φ φ', X.IsCylCoord z z' φ φ' := by
  have : Nonempty X.S := ⟨z⟩
  obtain ⟨g₀, hg₀⟩ := exists_spherePar (X := X.conn) (p := z) hs
  obtain ⟨g, hg, hg1, hg2⟩ := exists_spherePar_two hg₀ hne mem_connectedComponent hz'
  obtain ⟨φ, h1, h2, h3, h4, h5⟩ := exists_sphereChart hg holChart_etaS
  obtain ⟨φ', h1', h2', h3', h4', h5'⟩ := exists_sphereChart hg holChart_zetaS
  have h0 : zeroS ∈ zetaS.source := mem_zetaS_source.2 zeroS_ne_inftyS
  refine ⟨φ, φ', h1.isHolChart (by rw [h3, ← hg1]; exact ⟨_, inftyS_mem_etaS, rfl⟩) (by rw [← hg1, h5 _ inftyS_mem_etaS, etaS_inftyS]),
    h1'.isHolChart (by rw [h3', ← hg2]; exact ⟨_, h0, rfl⟩) (by rw [← hg2, h5' _ h0, zetaS_zeroS]), h2.trans etaS_target, h2'.trans zetaS_target, ?_, fun w hw => ?_⟩
  · have hr : (range g : Set X.S) = connectedComponent z := hg.range_eq
    rw [← hr, ← hg2]
    refine h3.trans ?_
    ext y
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨mem_range_self s, fun h => mem_etaS_source.1 hs (hg.inj h)⟩
    · rintro ⟨⟨s, rfl⟩, h⟩
      exact ⟨s, mem_etaS_source.2 fun hs => h (congrArg g hs), rfl⟩
  · refine (h4' w).trans (Eq.trans (congrArg g ?_) (h4 w⁻¹).symm)
    have ht : w⁻¹ ∈ etaS.target := by rw [etaS_target]; trivial
    have h6 : etaS.symm w⁻¹ ≠ inftyS := fun h => by
      have := etaS.right_inv ht
      rw [h, etaS_inftyS] at this
      exact inv_ne_zero hw this.symm
    have h7 : zetaS (etaS.symm w⁻¹) = w := by
      have h8 := stereo_mul (mem_zetaS_source.2 h6) (etaS.map_target ht)
      rw [etaS.right_inv ht] at h8
      exact (mul_inv_eq_one₀ hw).1 h8
    exact (congrArg zetaS.symm h7.symm).trans (zetaS.left_inv (mem_zetaS_source.2 h6))

namespace IsCylCoord

variable {φ φ' ψ ψ' : OpenPartialHomeomorph X.S ℂ}

theorem polar_neg (h : X.IsCylCoord z z' φ φ') (p : ℝ × ℝ) : X.polar φ' p = X.polar φ (-p) := by
  rw [polar, polar, h.inv _ (expPolar_ne_zero p)]
  refine congrArg φ.symm ?_
  rw [expPolar, expPolar, ← Complex.exp_neg]
  congr 1
  simp only [Prod.fst_neg, Prod.snd_neg]
  push_cast; ring

theorem symm_zero (h : X.IsCylCoord z z' φ φ') : φ.symm 0 = z := by rw [← h.pos.2.1, φ.left_inv h.pos.1]

theorem symm_zero' (h : X.IsCylCoord z z' φ φ') : φ'.symm 0 = z' := by rw [← h.neg.2.1, φ'.left_inv h.neg.1]

/-- **The coordinates are unique up to a factor**, `φ = μ ψ` and `φ' = μ⁻¹ ψ'`. -/
theorem change (h : X.IsCylCoord z z' φ φ') (h' : X.IsCylCoord z z' ψ ψ') : ∃ μ : ℂ, μ ≠ 0 ∧ (∀ v, X.dφ φ z v = μ * X.dφ ψ z v) ∧ ∀ v, X.dφ φ' z' v = μ⁻¹ * X.dφ ψ' z' v := by
  have : Nonempty X.S := ⟨z⟩
  have hs : φ.source = ψ.source := h.source.trans h'.source.symm
  have ht : ∀ w, w ∈ ψ.target := fun w => h'.target ▸ mem_univ w
  have ht' : ∀ w, w ∈ φ'.target := fun w => h.target' ▸ mem_univ w
  let T : ℂ → ℂ := fun w => φ (ψ.symm w)
  let T' : ℂ → ℂ := fun w => φ' (ψ'.symm w)
  have hT : Differentiable ℂ T := fun w => (p1ua_trans_analyticAt h'.pos.holChart h.pos.holChart (ht w) (by exact hs ▸ ψ.map_target (ht w))).differentiableAt
  obtain ⟨-, hT0, -⟩ := h.pos.analytic_change h'.pos
  obtain ⟨hT'a, hT'0, hd⟩ := h.neg.analytic_change h'.neg
  have hTn : ∀ w, w ≠ 0 → T w ≠ 0 := fun w hw h0 => by
    have h1 : ψ.symm w = z := by
      rw [← h.symm_zero, ← h0]
      exact (φ.left_inv (hs ▸ ψ.map_target (ht w))).symm
    exact hw (by rw [← ψ.right_inv (ht w), h1, h'.pos.2.1])
  have key : ∀ w, w ≠ 0 → T' w⁻¹ = (T w)⁻¹ := fun w hw => by
    have h1 : ψ'.symm w⁻¹ = φ'.symm (T w)⁻¹ := by
      rw [h'.inv _ (inv_ne_zero hw), inv_inv, h.inv _ (inv_ne_zero (hTn w hw)), inv_inv]
      exact (φ.left_inv (hs ▸ ψ.map_target (ht w))).symm
    change φ' (ψ'.symm w⁻¹) = _
    rw [h1, φ'.right_inv (ht' _)]
  -- the quotient is entire and has a limit at infinity
  have hg : Differentiable ℂ (dslope T 0) := fun w => ((Complex.differentiableOn_dslope (s := univ) Filter.univ_mem).2 hT.differentiableOn).differentiableAt univ_mem
  have hd' : HasDerivAt T' (deriv T' 0) 0 := hT'a.differentiableAt.hasDerivAt
  have hlim : Tendsto (dslope T 0) (cocompact ℂ) (𝓝 (deriv T' 0)⁻¹) := by
    have h1 : Tendsto (fun w => (slope T' 0 w)⁻¹) (𝓝[≠] 0) (𝓝 (deriv T' 0)⁻¹) := (hasDerivAt_iff_tendsto_slope.1 hd').inv₀ hd
    refine (h1.comp (Metric.cobounded_eq_cocompact (α := ℂ) ▸ Filter.tendsto_inv₀_cobounded')).congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with w hw
    have hw : w ≠ 0 := hw
    rw [comp_apply, dslope_of_ne _ hw, slope_def_field, slope_def_field, key w hw, show T' 0 = 0 from hT'0, show T 0 = 0 from hT0, sub_zero, sub_zero, sub_zero, sub_zero]
    field_simp
  have hc : ∀ w, dslope T 0 w = (deriv T' 0)⁻¹ := fun w => hg.apply_eq_of_tendsto_cocompact w hlim
  refine ⟨(deriv T' 0)⁻¹, inv_ne_zero hd, fun v => ?_, fun v => ?_⟩
  · rw [h.pos.dφ_change h'.pos, ← hc 0, dslope_same]
  · rw [h.neg.dφ_change h'.neg, inv_inv]

end IsCylCoord

/-! ## 2. Angles in charts -/

section Chart

variable {φ χ ψ ψ' : OpenPartialHomeomorph X.S ℂ}

theorem IsHolChart.dφ_surjective (hφ : X.IsHolChart φ x) : Surjective (X.dφ φ x) :=
  (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (X.dφ φ x : E2 →ₗ[ℝ] ℂ)) (by rw [Complex.finrank_real_complex]; exact finrank_euclideanSpace_fin)).1 hφ.dφ_injective

/-- The pairs of tangent vectors with `dφ(v) · dχ(w) ∈ ℝ_{>0} c`. -/
def raySet (X : NodedSurface) (φ χ : OpenPartialHomeomorph X.S ℂ) (x y : X.S) (c : ℂ) : Set (E2 × E2) := {v | ∃ r : ℝ, 0 < r ∧ X.dφ φ x v.1 * X.dφ χ y v.2 = r * c}

theorem angleClass_eq (hφ : X.IsHolChart φ x) (hχ : X.IsHolChart χ y) {v w : E2} (hv : v ≠ 0) (hw : w ≠ 0) : X.angleClass x y v w = X.raySet φ χ x y (X.dφ φ x v * X.dφ χ y w) := by
  have hv0 : X.dφ φ x v ≠ 0 := fun h => hv (hφ.dφ_injective (h.trans (map_zero _).symm))
  have hw0 : X.dφ χ y w ≠ 0 := fun h => hw (hχ.dφ_injective (h.trans (map_zero _).symm))
  have he : ∀ θ : ℝ, Complex.exp (2 * Real.pi * θ * Complex.I) * Complex.exp (2 * Real.pi * (-θ : ℝ) * Complex.I) = 1 := fun θ => by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
  ext ⟨v', w'⟩
  constructor
  · rintro ⟨r, r', hr, hr', θ, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    refine ⟨r * r', mul_pos hr hr', ?_⟩
    simp only [map_smul, hφ.dφ_rot, hχ.dφ_rot, Complex.real_smul]
    calc _ = (r * r' : ℂ) * (Complex.exp (2 * Real.pi * θ * Complex.I) * Complex.exp (2 * Real.pi * (-θ : ℝ) * Complex.I)) * (X.dφ φ x v * X.dφ χ y w) := by ring
      _ = _ := by rw [he]; push_cast; ring
  · rintro ⟨r, hr, h⟩
    have h : X.dφ φ x v' * X.dφ χ y w' = r * (X.dφ φ x v * X.dφ χ y w) := h
    have hv' : X.dφ φ x v' ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at h
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (mul_ne_zero hv0 hw0) h.symm
    set ζ : ℂ := X.dφ φ x v' / X.dφ φ x v with hζ
    have hζ0 : ζ ≠ 0 := div_ne_zero hv' hv0
    have hρ : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
    set θ : ℝ := Complex.arg ζ / (2 * Real.pi) with hθ
    have e1 : ζ = ‖ζ‖ * Complex.exp (2 * Real.pi * θ * Complex.I) := by
      have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      have : (2 * Real.pi * θ * Complex.I : ℂ) = Complex.arg ζ * Complex.I := by rw [hθ]; push_cast; field_simp
      rw [this, Complex.norm_mul_exp_arg_mul_I]
    have e2 : X.dφ φ x v' = ζ * X.dφ φ x v := by rw [hζ, div_mul_cancel₀ _ hv0]
    refine ⟨‖ζ‖, r / ‖ζ‖, hρ, div_pos hr hρ, θ, Prod.ext (hφ.dφ_injective ?_) (hχ.dφ_injective ?_)⟩
    · simp only [map_smul, hφ.dφ_rot, Complex.real_smul]
      rw [← mul_assoc, ← e1, e2]
    · simp only [map_smul, hχ.dφ_rot, Complex.real_smul]
      have h3 : ζ * X.dφ χ y w' = r * X.dφ χ y w := by
        refine mul_left_cancel₀ hv0 ?_
        calc _ = (ζ * X.dφ φ x v) * X.dφ χ y w' := by ring
          _ = _ := by rw [← e2, h]; ring
      refine mul_left_cancel₀ hζ0 (h3.trans ?_)
      have hn : (‖ζ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
      calc _ = (r : ℂ) * (Complex.exp (2 * Real.pi * θ * Complex.I) * Complex.exp (2 * Real.pi * (-θ : ℝ) * Complex.I)) * X.dφ χ y w := by rw [he, mul_one]
        _ = (‖ζ‖ * Complex.exp (2 * Real.pi * θ * Complex.I)) * (((r / ‖ζ‖ : ℝ) : ℂ) * (Complex.exp (2 * Real.pi * (-θ : ℝ) * Complex.I) * X.dφ χ y w)) := by push_cast; field_simp
        _ = _ := by rw [← e1]

/-- **Angles in charts.** -/
theorem isAngle_iff_chart (hφ : X.IsHolChart φ x) (hχ : X.IsHolChart χ y) {A : Set (E2 × E2)} : X.IsAngle x y A ↔ ∃ c : ℂ, c ≠ 0 ∧ A = X.raySet φ χ x y c := by
  constructor
  · rintro ⟨v, w, hv, hw, rfl⟩
    exact ⟨_, mul_ne_zero (fun h => hv (hφ.dφ_injective (h.trans (map_zero _).symm))) fun h => hw (hχ.dφ_injective (h.trans (map_zero _).symm)), angleClass_eq hφ hχ hv hw⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨v, hv⟩ := hφ.dφ_surjective 1
    obtain ⟨w, hw⟩ := hχ.dφ_surjective c
    refine ⟨v, w, ?_, ?_, ?_⟩
    · rintro rfl; rw [map_zero] at hv; exact one_ne_zero hv.symm
    · rintro rfl; rw [map_zero] at hw; exact hc hw.symm
    · rw [angleClass_eq hφ hχ, hv, hw, one_mul]
      · rintro rfl; rw [map_zero] at hv; exact one_ne_zero hv.symm
      · rintro rfl; rw [map_zero] at hw; exact hc hw.symm

/-! ## 3. The correspondence along a sphere with two punctures, and composed angles -/

/-- **The correspondence of the decorations at `z'` and at `z` along the rays `t = const`.** -/
def cylAngle (X : NodedSurface) (z' z : X.S) : Set (E2 × E2) := {v | ∃ φ φ', X.IsCylCoord z z' φ φ' ∧ v ∈ X.raySet φ' φ z' z 1}

/-- It does not depend on the coordinates. -/
theorem IsCylCoord.cylAngle_eq {φ φ' : OpenPartialHomeomorph X.S ℂ} (h : X.IsCylCoord z z' φ φ') : X.cylAngle z' z = X.raySet φ' φ z' z 1 := by
  refine Subset.antisymm ?_ fun v hv => ⟨φ, φ', h, hv⟩
  rintro v ⟨ψ, ψ', h', r, hr, hv⟩
  obtain ⟨μ, hμ, h1, h2⟩ := h.change h'
  refine ⟨r, hr, ?_⟩
  rw [h1, h2, ← hv]
  field_simp

/-- The composition of the correspondences `A`, `C`, `A'`. -/
def compAngle (A C A' : Set (E2 × E2)) : Set (E2 × E2) := {v | ∃ w u, (v.1, w) ∈ A ∧ (w, u) ∈ C ∧ (u, v.2) ∈ A'}

/-- **The composition of the angles at both ends of a sphere with two punctures is an angle.** -/
theorem IsAngle.comp {φ φ' : OpenPartialHomeomorph X.S ℂ} (hc : X.IsCylCoord z z' φ φ') {A A' : Set (E2 × E2)} (hA : X.IsAngle x z' A) (hA' : X.IsAngle z y A') :
    X.IsAngle x y (compAngle A (X.cylAngle z' z) A') := by
  obtain ⟨χ, hχ⟩ := X.exists_isHolChart x
  obtain ⟨ψ, hψ⟩ := X.exists_isHolChart y
  obtain ⟨a, ha, rfl⟩ := (isAngle_iff_chart hχ hc.neg).1 hA
  obtain ⟨b, hb, rfl⟩ := (isAngle_iff_chart hc.pos hψ).1 hA'
  refine (isAngle_iff_chart hχ hψ).2 ⟨a * b, mul_ne_zero ha hb, ?_⟩
  rw [hc.cylAngle_eq]
  ext ⟨v, v'⟩
  constructor
  · rintro ⟨w, u, ⟨r₁, h1, e1⟩, ⟨r₂, h2, e2⟩, ⟨r₃, h3, e3⟩⟩
    refine ⟨r₁ * r₃ / r₂, by positivity, ?_⟩
    have hr : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h2.ne'
    simp only at e1 e2 e3 ⊢
    push_cast
    rw [mul_one] at e2
    field_simp
    calc _ = (X.dφ χ x v * X.dφ φ' z' w) * (X.dφ φ z u * X.dφ ψ y v') := by rw [← e2]; ring
      _ = _ := by rw [e1, e3]; ring
  · rintro ⟨r, hr, e⟩
    simp only at e
    have hv : X.dφ χ x v ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at e
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (mul_ne_zero ha hb) e.symm
    obtain ⟨w, hw⟩ := hc.neg.dφ_surjective (a / X.dφ χ x v)
    obtain ⟨u, hu⟩ := hc.pos.dφ_surjective (X.dφ χ x v / a)
    refine ⟨w, u, ⟨1, one_pos, ?_⟩, ⟨1, one_pos, ?_⟩, ⟨r, hr, ?_⟩⟩
    · simp only [hw]; field_simp; simp
    · simp only [hw, hu]; field_simp; simp
    · simp only [hu]
      rw [div_mul_eq_mul_div, e]; field_simp

end Chart

end NodedSurface

/-! ## 4. Orbit cylinders -/

section Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {X : NodedSurface}

/-- **The component with the positive puncture `z` and the negative puncture `z'` is an orbit cylinder**: in coordinates `e^{-2π(s+it)}` of the sphere with the punctures `z, z'`, the map is `(T s + c, γ(k t))`. -/
def BuildingData.IsOrbitCyl (B : BuildingData H X) (z z' : X.S) : Prop :=
  ∃ φ φ', X.IsCylCoord z z' φ φ' ∧ ∃ P : orbits H, B.orbit z = some P ∧ ∃ γ ∈ P.1.reps, ∃ c : ℝ, ∀ p : ℝ × ℝ, B.a (X.polar φ p) = P.1.T * p.1 + c ∧ B.u (X.polar φ p) = γ.1 ((P.1.k * p.2 : ℝ) : S¹)

/-- **The limits along corresponding rays exist, are unique, and agree.** -/
theorem BuildingData.IsOrbitCyl.isDirLimit_iff [T2Space Q] {B : BuildingData H X} {z z' : X.S} (h : B.IsOrbitCyl z z') {w u : E2} (hwu : (w, u) ∈ X.cylAngle z' z) :
    ∃ q₀, ∀ q, (X.IsDirLimit B.u z' w q ↔ q = q₀) ∧ (X.IsDirLimit B.u z u q ↔ q = q₀) := by
  obtain ⟨φ, φ', hc, P, -, γ, hγ, c, h1⟩ := h
  have h0 : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ℝ × ℝ → V}, (∀ p, F p = 0) → P1WiEnd 3 1 F := fun {V _ _ F} hF =>
    P1WiEnd.congr (EndClass.const zero_le_one (0 : V)) (s₁ := 0) fun p _ => by rw [hF, sub_zero]
  have r1 : X.EndRep 3 1 1 P.1 B.a B.u φ c γ := ⟨h0 fun p => by rw [(h1 p).1]; ring, fun f _ => h0 fun p => by rw [(h1 p).2, one_mul, sub_self]⟩
  have r2 : X.EndRep 3 1 (-1) P.1 B.a B.u φ' c γ := ⟨h0 fun p => by rw [hc.polar_neg, (h1 _).1, Prod.fst_neg]; ring, fun f _ => h0 fun p => by
    rw [hc.polar_neg, (h1 _).2, Prod.snd_neg, show (P.1.k : ℝ) * -p.2 = -1 * P.1.k * p.2 by ring, sub_self]⟩
  have hp : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  rw [hc.cylAngle_eq] at hwu
  obtain ⟨r, hr, e⟩ := hwu
  simp only [mul_one] at e
  have hu : u ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_zero] at e
    exact hr.ne (Complex.ofReal_eq_zero.1 e.symm).symm
  obtain ⟨ρ, hρ, θ, hθ⟩ := hc.pos.exists_dir hu
  have hw : X.dφ φ' z' w = (r / ρ : ℝ) * Complex.exp (-2 * Real.pi * (-θ : ℝ) * Complex.I) := by
    have h2 : (ρ : ℂ) * Complex.exp (-2 * Real.pi * θ * Complex.I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (Complex.exp_ne_zero _)
    rw [hθ] at e
    refine mul_right_cancel₀ h2 (e.trans ?_)
    have h3 : Complex.exp (-2 * Real.pi * (-θ : ℝ) * Complex.I) * Complex.exp (-2 * Real.pi * θ * Complex.I) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
    have h4 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
    calc (r : ℂ) = (r / ρ * ρ) * 1 := by field_simp
      _ = _ := by rw [← h3]; push_cast; ring
  refine ⟨_, fun q => ⟨?_, r1.isDirLimit_iff (Or.inl rfl) le_rfl hp hc.pos hρ hθ⟩⟩
  rw [r2.isDirLimit_iff (Or.inr rfl) le_rfl hp hc.neg (div_pos hr hρ) hw, show (-1 * (P.1.k : ℝ) * -θ) = 1 * P.1.k * θ by ring]

end Orbit

end SFT
