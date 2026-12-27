import SFT.Building.StandardCylinders
import SFT.Building.DropCylinderDrop
import SFT.Perturbation.PieceLimitsChain

/-!
# Angles along chains of trivial cylinders

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, Geom. Topol. 7 (2003), 7.2 and 10; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4.

If trivial cylinders are inserted between a positive puncture `x` and a negative puncture `y`, the matching angles at the new pairs have to be chosen such that the composed angle is the given one. In charts `φ` at `x` and `χ` at `y` an angle is a set
`{(v, w) | dφ(v) dχ(w) ∈ ℝ_{>0} c}`, `c ≠ 0`.

* **`NodedSurface.Fits u φ χ x y c`**: `u` has the same limits along corresponding rays.
* `EndRep.exists_fits`: there is such a `c`, if `u` has the same periodic orbit as limit at `x` and at `y`. `EndRep.fits_one`: `c = 1`, if the parametrizations are the same.
* **`Fits.solve`**: from the angles at `(x, z')` and `(x, y)`, and `c = 1` at `(z, z')`, the angle at `(z, y)`. With `z`, `z'` the punctures of a trivial cylinder this is the last angle of a chain.
* `CylEnd.isCylCoord_sp`, **`NodedSurface.IsEmb.exists_cylEnds`**: the coordinates of an embedded cylinder and the ends of the map on it.
* `NodedSurface.IsEmb.exists_push_endRep`: ends on embedded surfaces.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

open NodedSurface CylEnd

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  {X Y : NodedSurface}

/-! ## 1. Matching constants -/

/-- **The map `u` has the same limits along the rays which correspond by the angle with the constant `c`** in the charts `φ`, `χ`. -/
def NodedSurface.Fits (u : X.S → Q) (φ χ : OpenPartialHomeomorph X.S ℂ) (x y : X.S) (c : ℂ) : Prop :=
  ∀ v ∈ X.raySet φ χ x y c, ∃ q, X.IsDirLimit u x v.1 q ∧ X.IsDirLimit u y v.2 q

namespace NodedSurface

variable {k k' : ℕ} {d d' ε : ℝ} {P : PeriodicOrbit E Q} {a : X.S → ℝ} {u : X.S → Q} {x y z z' : X.S} {φ χ ψ ψ' φ₀ χ₀ : OpenPartialHomeomorph X.S ℂ} {c c' : ℝ} {γ γ' : EmbeddedLoop E Q}

/-- The limits along rays are unique. -/
theorem EndRep.dirLimit_unique (hε : IsEndSign ε) (hk : 3 ≤ k) (hd : d < 2 * Real.pi) (hφ : X.IsHolChart φ x) (h : X.EndRep k d ε P a u φ c γ) {v : E2} (hv : v ≠ 0) {q q' : Q}
    (h1 : X.IsDirLimit u x v q) (h2 : X.IsDirLimit u x v q') : q = q' := by
  obtain ⟨r, hr, θ, e⟩ := hφ.exists_dir hv
  exact ((h.isDirLimit_iff hε hk hd hφ hr e).1 h1).trans ((h.isDirLimit_iff hε hk hd hφ hr e).1 h2).symm

/-- **There is a matching constant.** -/
theorem EndRep.exists_fits (hk : 3 ≤ k) (hd : d < 2 * Real.pi) (hd' : d' < 2 * Real.pi) (hφ₀ : X.IsHolChart φ₀ x) (hχ₀ : X.IsHolChart χ₀ y) (hγ : γ ∈ P.reps) (hγ' : γ' ∈ P.reps)
    (h : X.EndRep k d 1 P a u φ₀ c γ) (h' : X.EndRep k d' (-1) P a u χ₀ c' γ') (hφ : X.IsHolChart φ x) (hχ : X.IsHolChart χ y) : ∃ e : ℂ, e ≠ 0 ∧ X.Fits u φ χ x y e := by
  obtain ⟨A, hA, h1⟩ := exists_matching_angle hk hd hd' hφ₀ hχ₀ hγ hγ' h h'
  obtain ⟨e, he, rfl⟩ := (isAngle_iff_chart hφ hχ).1 hA
  exact ⟨e, he, h1⟩

/-- **The same parametrization at both ends**: the constant `1` matches. -/
theorem EndRep.fits_one (hk : 3 ≤ k) (hd : d < 2 * Real.pi) (hd' : d' < 2 * Real.pi) (hφ : X.IsHolChart φ x) (hχ : X.IsHolChart χ y) (h : X.EndRep k d 1 P a u φ c γ) (h' : X.EndRep k d' (-1) P a u χ c' γ) :
    X.Fits u φ χ x y 1 := by
  rintro ⟨w, v⟩ ⟨r, hr, e⟩
  simp only [mul_one] at e
  have hv : v ≠ 0 := by
    rintro rfl
    rw [map_zero, mul_zero] at e
    exact hr.ne (Complex.ofReal_eq_zero.1 e.symm).symm
  obtain ⟨ρ, hρ, θ, hθ⟩ := hχ.exists_dir hv
  have hw : X.dφ φ x w = (r / ρ : ℝ) * Complex.exp (-2 * Real.pi * (-θ : ℝ) * Complex.I) := by
    have h2 : (ρ : ℂ) * Complex.exp (-2 * Real.pi * θ * Complex.I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hρ.ne') (Complex.exp_ne_zero _)
    rw [hθ] at e
    refine mul_right_cancel₀ h2 (e.trans ?_)
    have h3 : Complex.exp (-2 * Real.pi * (-θ : ℝ) * Complex.I) * Complex.exp (-2 * Real.pi * θ * Complex.I) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
    have h4 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
    calc (r : ℂ) = (r / ρ * ρ) * 1 := by field_simp
      _ = _ := by rw [← h3]; push_cast; ring
  refine ⟨_, (h.isDirLimit_iff (Or.inl rfl) hk hd hφ (div_pos hr hρ) hw).2 rfl, (h'.isDirLimit_iff (Or.inr rfl) hk hd' hχ hρ hθ).2 ?_⟩
  rw [show (1 * (P.k : ℝ) * -θ) = -1 * P.k * θ by ring]

/-- **The last angle of a chain.** If `(x, z')` has the constant `a`, `(z, z')` the constant `1` and `(x, y)` the constant `t`, then `(z, y)` has the constant `t / a`. -/
theorem Fits.solve (hφ : X.IsHolChart φ x) (hψ' : X.IsHolChart ψ' z') {e t : ℂ} (he : e ≠ 0) (ht : t ≠ 0)
    (hx : ∀ v : E2, v ≠ 0 → ∀ q q', X.IsDirLimit u x v q → X.IsDirLimit u x v q' → q = q') (hz' : ∀ v : E2, v ≠ 0 → ∀ q q', X.IsDirLimit u z' v q → X.IsDirLimit u z' v q' → q = q')
    (h1 : X.Fits u φ ψ' x z' e) (h2 : X.Fits u ψ ψ' z z' 1) (h3 : X.Fits u φ χ x y t) : X.Fits u ψ χ z y (t / e) := by
  rintro ⟨v, w⟩ ⟨r, hr, h⟩
  simp only at h
  have hv : X.dφ ψ z v ≠ 0 := fun h0 => by
    rw [h0, zero_mul] at h
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (div_ne_zero ht he) h.symm
  obtain ⟨v', hv'⟩ := hψ'.dφ_surjective (X.dφ ψ z v)⁻¹
  obtain ⟨v₀, hv₀⟩ := hφ.dφ_surjective (e * X.dφ ψ z v)
  have n' : v' ≠ 0 := by rintro rfl; rw [map_zero] at hv'; exact inv_ne_zero hv hv'.symm
  have n₀ : v₀ ≠ 0 := by rintro rfl; rw [map_zero] at hv₀; exact mul_ne_zero he hv hv₀.symm
  obtain ⟨q₁, a1, a2⟩ := h1 (v₀, v') ⟨1, one_pos, by simp only [hv₀, hv']; field_simp; simp⟩
  obtain ⟨q₂, b1, b2⟩ := h2 (v, v') ⟨1, one_pos, by simp only [hv']; field_simp; simp⟩
  obtain ⟨q₃, c1, c2⟩ := h3 (v₀, w) ⟨r, hr, by simp only [hv₀]; rw [mul_assoc, h]; field_simp⟩
  obtain rfl := hz' v' n' _ _ a2 b2
  obtain rfl := hx v₀ n₀ _ _ a1 c1
  exact ⟨_, b1, c2⟩

/-! ## 2. Ends on embedded surfaces -/

section Push

variable {κ : Y.S → X.S} {b : Y.S → ℝ} {w : Y.S → Q} {y₀ : Y.S} {η : OpenPartialHomeomorph Y.S ℂ}

theorem EndRep.push {φ : OpenPartialHomeomorph X.S ℂ} (h5 : ∀ p, X.polar φ p = κ (Y.polar η p)) (ha : ∀ y, a (κ y) = b y) (hu : ∀ y, u (κ y) = w y) (hr : Y.EndRep k d ε P b w η c γ) : X.EndRep k d ε P a u φ c γ := by
  refine ⟨?_, fun f hf => ?_⟩
  · simp only [h5, ha]; exact hr.a_cls
  · simp only [h5, hu]; exact hr.u_cls f hf

/-- **An end on `Y` is an end on `X`**, in the coordinate pushed forward. -/
theorem IsEmb.exists_push_endRep (h : IsEmb (X := X) (Y := Y) κ) (ha : ∀ y, a (κ y) = b y) (hu : ∀ y, u (κ y) = w y) (hη : Y.IsHolChart η y₀) (hr : Y.EndRep k d ε P b w η c γ) :
    ∃ φ, X.IsHolChart φ (κ y₀) ∧ X.EndRep k d ε P a u φ c γ := by
  obtain ⟨φ, h1, -, -, h4⟩ := h.exists_push hη
  exact ⟨φ, h1, hr.push (fun p => h4 _) ha hu⟩

end Push

end NodedSurface

/-! ## 3. Embedded cylinders -/

namespace CylEnd

/-- The standard coordinates of the sphere with two punctures. -/
theorem isCylCoord_sp : Sp.IsCylCoord p0 pI zt et where
  pos := hz
  neg := he
  target := eq_univ_of_forall tz
  target' := eq_univ_of_forall te
  source := by
    have := Building.connected_Sp
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    ext y
    exact (mem_zt_source.trans (not_congr ⟨fun h => congrArg (sp ()) h, fun h => congrArg Sigma.snd h⟩)).trans ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  inv w hw := by
    obtain ⟨p, rfl⟩ : ∃ p, expPolar p = w := by
      obtain ⟨p, hp⟩ := exists_expPolar_eq hw
      exact ⟨p, hp.1⟩
    rw [← expPolar_neg]
    exact (polar_e p).trans (polar_z (-p)).symm

end CylEnd

/-- **An embedded cylinder**: coordinates, and the ends of a map which is the trivial cylinder on it. -/
theorem NodedSurface.IsEmb.exists_cylEnds {κ : CylEnd.Sp.S → X.S} (h : NodedSurface.IsEmb (X := X) (Y := CylEnd.Sp) κ) {P : orbits H} {a : X.S → ℝ} {u : X.S → Q} (ha : ∀ y, a (κ y) = cylA P.1 y) (hu : ∀ y, u (κ y) = cylU P.1 (par P) y) :
    ∃ φ φ', X.IsCylCoord (κ p0) (κ pI) φ φ' ∧ ∀ (k : ℕ) {d : ℝ}, 0 ≤ d → X.EndRep k d 1 P.1 a u φ 0 (par P) ∧ X.EndRep k d (-1) P.1 a u φ' 0 (par P) := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := h.exists_push hz
  obtain ⟨φ', h1', h2', h3', h4'⟩ := h.exists_push he
  have h5 : ∀ p, X.polar φ p = κ (CylEnd.Sp.polar zt p) := fun p => h4 _
  have h5' : ∀ p, X.polar φ' p = κ (CylEnd.Sp.polar et p) := fun p => h4' _
  have c := isCylCoord_sp
  refine ⟨φ, φ', ⟨h1, h1', h3.trans c.target, h3'.trans c.target', ?_, fun w hw => ?_⟩, fun k d hd => ⟨(endRep_z (γ := par P) k hd).push h5 ha hu, (endRep_e (γ := par P) k hd).push h5' ha hu⟩⟩
  · rw [← φ.symm_image_target_eq_source, h3, ← h.image_component, ← image_singleton, ← image_sdiff h.injective, ← c.source, ← zt.symm_image_target_eq_source, image_image]
    exact image_congr fun w _ => h4 w
  · rw [h4, h4', c.inv w hw]

end SFT
