import SFT.Building.IndexGlueClose
import SFT.Building.BuildingNecks

/-!
# Ends in given coordinates up to a rotation

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lemma 18.13, Lectures 8.2 and 10.1; preparation for the first Chern number of a glued building.

* `rotChart ϑ φ`: the coordinate with `σ'(s, t) = σ(s, t + ϑ)`; `OrbitEndAt.exists_rotChart`: an end over a periodic orbit has a given parametrization of the orbit in such a coordinate.
* **`Building.exists_orbitData_chart`**: a building has orbit data in given coordinates up to rotations, where the trivialization at a puncture depends only on the periodic orbit.
* `GlueGeom.rotate`: rotations of the coordinates in the data of a glued surface.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Glue

/-! ## 1. Rotations -/

variable {X X' : NodedSurface}

/-- The coordinate `e^{2πiϑ} φ`. -/
def rotChart (ϑ : ℝ) (φ : OpenPartialHomeomorph X.S ℂ) : OpenPartialHomeomorph X.S ℂ :=
  NodedSurface.mulChart (Units.mk0 (Complex.exp (2 * Real.pi * (ϑ * Complex.I))) (Complex.exp_ne_zero _)) φ

lemma isHolChart_rotChart {φ : OpenPartialHomeomorph X.S ℂ} {x : X.S} (h : X.IsHolChart φ x) (ϑ : ℝ) : X.IsHolChart (rotChart ϑ φ) x := (h.mulChart _).1

lemma inv_mul_expPolar (ϑ : ℝ) (p : ℝ × ℝ) : (Complex.exp (2 * Real.pi * (ϑ * Complex.I)))⁻¹ * expPolar p = expPolar (p.1, p.2 + ϑ) := by
  rw [← Complex.exp_neg, expPolar, expPolar, ← Complex.exp_add]
  congr 1; push_cast; ring

/-- `σ'(s, t) = σ(s, t + ϑ)`. -/
lemma polar_rotChart (ϑ : ℝ) (φ : OpenPartialHomeomorph X.S ℂ) (p : ℝ × ℝ) : X.polar (rotChart ϑ φ) p = X.polar φ (p.1, p.2 + ϑ) := by
  change φ.symm (((Units.mk0 (Complex.exp (2 * Real.pi * (ϑ * Complex.I))) (Complex.exp_ne_zero _))⁻¹ : ℂˣ) * expPolar p) = _
  rw [Units.val_inv_eq_inv_val]
  exact congrArg φ.symm (inv_mul_expPolar ϑ p)

lemma target_rotChart (ϑ : ℝ) (φ : OpenPartialHomeomorph X.S ℂ) (p : ℝ × ℝ) : expPolar p ∈ (rotChart ϑ φ).target ↔ expPolar (p.1, p.2 + ϑ) ∈ φ.target := by
  rw [← inv_mul_expPolar]
  change (((Units.mk0 (Complex.exp (2 * Real.pi * (ϑ * Complex.I))) (Complex.exp_ne_zero _))⁻¹ : ℂˣ) : ℂ) * expPolar p ∈ φ.target ↔ _
  rw [Units.val_inv_eq_inv_val]
  exact Iff.rfl

section Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}
  {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} {x : X.S}

/-- **An end over a periodic orbit with a given parametrization**, after a rotation of the coordinate. -/
theorem _root_.SFT.OrbitEndAt.exists_rotChart {φ : OpenPartialHomeomorph X.S ℂ} {ε c : ℝ} {P : PeriodicOrbit E Q} {γ γ₁ : EmbeddedLoop E Q} (h : OrbitEndAt W J a u x φ ε c P γ) (h₁ : γ₁ ∈ P.reps) :
    ∃ ϑ : ℝ, OrbitEndAt W J a u x (rotChart ϑ φ) ε c P γ₁ := by
  obtain ⟨θ, hθ⟩ := (P.mem_reps_iff h.mem).1 h₁
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have hk : (P.k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := P.one_le; omega)
  have hε := h.sign.mul_self
  let τ : ℝ := ε * r / P.k
  have hτ : ε * P.k * τ = r := by
    simp only [τ]; field_simp; linear_combination r * hε
  let μ : ℂˣ := Units.mk0 (Complex.exp (2 * Real.pi * (τ * Complex.I))) (Complex.exp_ne_zero _)
  have hφ := h.end_.hol
  have hφ' : X.IsHolChart (NodedSurface.mulChart μ φ) x := (hφ.mulChart μ).1
  have hd : deriv (fun w => φ ((NodedSurface.mulChart μ φ).symm w)) 0 = (μ : ℂ)⁻¹ := by
    have h0 : (μ : ℂ)⁻¹ * 0 ∈ φ.target := by rw [mul_zero, ← hφ.2.1]; exact φ.map_source hφ.1
    have h1 : (fun w => φ ((NodedSurface.mulChart μ φ).symm w)) =ᶠ[𝓝 0] fun w => (μ : ℂ)⁻¹ * w := by
      have h2 : ContinuousAt (fun w : ℂ => (μ : ℂ)⁻¹ * w) 0 := by fun_prop
      filter_upwards [h2.eventually (φ.open_target.mem_nhds h0)] with w hw
      exact φ.right_inv hw
    rw [h1.deriv_eq, deriv_const_mul_id']
  have key : ∀ k m, 2 ≤ k → X.EndRep k (W.w m x) ε P a u (NodedSurface.mulChart μ φ) c γ₁ := fun k m hk2 => by
    have h1 : X.EndRep k (W.w m x) ε P a u φ c γ := ⟨h.end_.a_cls k m, fun f hf => h.end_.u_cls f hf k m⟩
    obtain ⟨z, h2, h3⟩ := h1.change h.sign hk2 (W.w_pos m x).le (W.lt m x) hφ hφ'
    have h4 : Complex.exp (-2 * Real.pi * z) = Complex.exp (-2 * Real.pi * (τ * Complex.I)) := by
      rw [← h2, hd, ← Units.val_inv_eq_inv_val]
      change (Complex.exp (2 * Real.pi * (τ * Complex.I)))⁻¹ = _
      rw [← Complex.exp_neg]; congr 1; ring
    obtain ⟨N, hN⟩ := Complex.exp_eq_exp_iff_exists_int.1 h4
    have h5 : z = τ * Complex.I - N * Complex.I := by
      have hp : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      refine mul_left_cancel₀ (neg_ne_zero.2 hp) ?_
      linear_combination hN
    have h6 : z.re = 0 := by rw [h5]; simp
    have h7 : z.im = τ - N := by rw [h5]; simp
    have h8 : loopRot γ ((ε * P.k * z.im : ℝ) : S¹) = γ₁ := by
      refine Subtype.ext (funext fun t => ?_)
      rw [hθ]
      change γ.1 (t + ((ε * P.k * z.im : ℝ) : S¹)) = γ.1 (t + (r : S¹))
      have h9 : ((ε * P.k * z.im : ℝ) : S¹) = (r : S¹) := by
        have h10 : ε * P.k * z.im - r = -(ε * P.k * N) := by rw [h7]; linear_combination hτ
        refine sub_eq_zero.1 ((AddCircle.coe_sub _ _ _).symm.trans ?_)
        rw [h10, AddCircle.coe_eq_zero_iff]
        rcases h.sign with he | he
        · exact ⟨-(P.k * N), by rw [he, zsmul_one]; push_cast; ring⟩
        · exact ⟨P.k * N, by rw [he, zsmul_one]; push_cast; ring⟩
      rw [h9]
    rw [h6, mul_zero, add_zero, h8] at h3
    exact h3
  have e : ∀ t : ℝ, γ₁.1 ((ε * P.k * t : ℝ) : S¹) = γ.1 ((ε * P.k * (t + τ) : ℝ) : S¹) := fun t => by
    rw [hθ, mul_add, hτ, AddCircle.coe_add]
  have ht : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t : ℝ => t + τ := contMDiff_iff_contDiff.2 (contDiff_id.add contDiff_const)
  have e' : (fun t : ℝ => γ₁.1 ((ε * P.k * t : ℝ) : S¹)) = (fun t : ℝ => γ.1 ((ε * P.k * t : ℝ) : S¹)) ∘ fun t => t + τ := funext e
  refine ⟨τ, h.sign, h.reeb, h₁, h.adm, hφ', ?_, fun t => ?_, fun t => ?_, fun k m => ?_, fun f hf k m => ?_⟩
  · rw [e']; exact h.end_.smooth.comp ht
  · have h1 := h.end_.per (t + τ)
    rw [e, e]
    exact (congrArg (fun r : ℝ => γ.1 (r : S¹)) (by ring)).trans h1
  · have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + τ) t (ContinuousLinearMap.id ℝ ℝ) := ((hasFDerivAt_id (𝕜 := ℝ) t).add_const τ).hasMFDerivAt
    have h2 := ((h.end_.smooth.mdifferentiableAt (x := t + τ) (by simp)).hasMFDerivAt.comp t h1).mfderiv
    have h3 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ₁.1 ((ε * P.k * t : ℝ) : S¹)) t : ℝ →L[ℝ] E) 1 =
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ.1 ((ε * P.k * t : ℝ) : S¹)) (t + τ) : ℝ →L[ℝ] E) 1 := by
      rw [e']; exact congrArg (fun T : ℝ →L[ℝ] E => T 1) h2
    have h4 := h.end_.eq (t + τ)
    rw [h3, e]; exact h4
  · exact ((key (max k 2) m (le_max_right _ _)).a_cls).mono (le_max_left _ _)
  · exact ((key (max k 2) m (le_max_right _ _)).u_cls f hf).mono (le_max_left _ _)

end Orbit

/-! ## 2. Orbit data in given coordinates -/

section Data

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ}

variable (J) in
/-- **A trivialization for every periodic orbit.** -/
theorem exists_trivs : ∃ (γ : orbits H → EmbeddedLoop E Q) (ψ : orbits H → SpecialCoord J (stdCS (n - 1))), ∀ P : orbits H, γ P ∈ P.1.reps ∧ (ψ P).loop = (γ P).1 := by
  choose γ hγ using fun P : orbits H => P.1.reps_nonempty
  choose ψ hψ using fun P : orbits H => lemma_18_13_std (J := J) P.2 (γ P) (hγ P)
  exact ⟨γ, ψ, fun P => ⟨hγ P, hψ P⟩⟩

variable {d : WeightSequence J} {α : Building H 3 (d.δ 0).δ}

/-- **Orbit data in given coordinates up to rotations**, with the trivializations `ψ_P`. -/
theorem exists_orbitData_chart (hl : ∀ m, α.IsLevel d m) {γ : orbits H → EmbeddedLoop E Q} {ψ : orbits H → SpecialCoord J (stdCS (n - 1))} (hψ : ∀ P : orbits H, γ P ∈ P.1.reps ∧ (ψ P).loop = (γ P).1)
    (φ : (α.ends d).Γ → OpenPartialHomeomorph α.dom.S ℂ) (hφ : ∀ x, α.dom.IsHolChart (φ x) x.1) :
    ∃ (𝒪 : OrbitData (α.ends d) J α.data.a α.data.u) (ϑ : (α.ends d).Γ → ℝ), (∀ x, 𝒪.φ x = rotChart (ϑ x) (φ x)) ∧ ∀ x P, α.data.orbit x.1 = some P → 𝒪.P x = P.1 ∧ 𝒪.ψ x = ψ P := by
  have hB := α.isBuilding
  choose P hP using fun x : (α.ends d).Γ => hB.exists_orbit x.2
  have h1 : ∀ x : (α.ends d).Γ, ∃ ε : ℝ, IsEndSign ε ∧ ∀ m, α.dom.HasEnd (2 + m + 1) ((d.δ m).δ (some (P x))) ε (P x).1 α.data.a α.data.u x.1 := fun x => by
    rcases x.2 with hx | hx
    · exact ⟨1, Or.inl rfl, fun m => (hl m).end_pos _ hx _ (hP x)⟩
    · exact ⟨-1, Or.inr rfl, fun m => (hl m).end_neg _ hx _ (hP x)⟩
  choose ε hε hE using h1
  choose c γ' h2 using fun x => BuildingData.IsBuilding.orbitEndAt_chart hl hB.finite_punct (hP x) (hε x) (hE x) (hφ x)
  choose ϑ h3 using fun x => (h2 x).exists_rotChart (hψ (P x)).1
  refine ⟨⟨fun x => rotChart (ϑ x) (φ x), ε, c, fun x => (P x).1, fun x => γ (P x), h3, fun x => ψ (P x), fun x => (hψ (P x)).2⟩, ϑ, fun x => rfl, fun x R hR => ?_⟩
  obtain rfl : P x = R := Option.some.inj ((hP x).symm.trans hR)
  exact ⟨rfl, rfl⟩

end Data

/-! ## 3. Rotations of the coordinates of a glued surface -/

/-- **The same glued surface with rotated coordinates.** -/
def GlueGeom.rotate {P : Set X.S} {P' : Set X'.S} (𝒩 : GlueGeom X X' P P') (ϑ : X.S → ℝ) : GlueGeom X X' P P' where
  pr := 𝒩.pr
  N := 𝒩.N
  sub := 𝒩.sub
  φ z := rotChart (ϑ z) (𝒩.φ z)
  hol z hz := isHolChart_rotChart (𝒩.hol z hz) _
  S₀ := 𝒩.S₀
  m := 𝒩.m
  hm := 𝒩.hm
  target z hz p hp := (target_rotChart _ _ p).2 (𝒩.target z hz (p.1, p.2 + ϑ z) hp)
  sep z hz w hw p hp := by rw [polar_rotChart]; exact 𝒩.sep z hz w hw (p.1, p.2 + ϑ z) hp
  disj z hz w hw hne p q hp hq := by rw [polar_rotChart, polar_rotChart]; exact 𝒩.disj z hz w hw hne (p.1, _) (q.1, _) hp hq
  smooth_core y hy h := 𝒩.smooth_core y hy fun z hz p hp h' => h z hz (p.1, p.2 - ϑ z) hp (by rw [polar_rotChart]; simpa using h')
  smooth_neck z hz p hp hpm := by rw [polar_rotChart]; exact 𝒩.smooth_neck z hz (p.1, p.2 + ϑ z) hp hpm
  τ := 𝒩.τ
  θ z := 𝒩.θ z - ϑ z - ϑ (𝒩.τ z)
  τ_mem := 𝒩.τ_mem
  τ_τ := 𝒩.τ_τ
  τ_ne := 𝒩.τ_ne
  m_τ := 𝒩.m_τ
  neck z hz t := by
    rw [polar_rotChart, polar_rotChart, 𝒩.neck z hz]
    congr 3; ring

end SFT.Glue
