import SFT.Orientation.ChartIndep
import SFT.Building.Decoration
import SFT.Hamiltonian.Markers

/-!
# Coordinates with given asymptotic markers

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.2 and §1.8; Bourgeois–Mohnke, *Coherent orientations in symplectic field theory* (arXiv math/0102095), §4.

An asymptotic marker at a puncture is a ray in the tangent space along which the map converges to the base point of the orbit. A holomorphic coordinate `φ` is adapted to the marker if it maps the ray to the positive real axis.

* `OrbitFrames.IsBased`: the trivializations of the orbits start at the base points; `OrbitFrames.exists_isBased`: every system of trivializations is based at base points in the sense of `IsBase`;
* `OrbitData.Marked`: the coordinates at the punctures are adapted to given rays;
* **`OrbitData.Marked.angle`**: two adapted systems have the same markers in the sense of `Angle … 0`, so that `mapOr_marker` applies;
* **`OrbitData.exists_marked`**: for rays along which the map converges to the base points there are adapted coordinates in which the parametrizations of the orbits are the chosen ones.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT

open EndSystem EndSystem.EndBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {a : X.S → ℝ} {u : X.S → Q}

/-- **The trivializations of the orbits start at the base points.** -/
def _root_.SFT.Orientation.OrbitFrames.IsBased {d : WeightSelector J} {k : ℕ} (𝔉 : OrbitFrames d k) (bp : orbits H → Q) : Prop := ∀ P, (𝔉.ψ P).loop 0 = bp P

/-- Every system of trivializations has base points. -/
theorem _root_.SFT.Orientation.OrbitFrames.exists_isBased {d : WeightSelector J} {k : ℕ} (𝔉 : OrbitFrames d k) : ∃ bp : orbits H → Q, IsBase H bp ∧ 𝔉.IsBased bp :=
  ⟨fun P => (𝔉.ψ P).loop 0, fun P => by
    obtain ⟨γ, hγ, h⟩ := 𝔉.isFor P
    exact ⟨γ, hγ, 0, (congrFun h 0).symm⟩, fun _ => rfl⟩

namespace OrbitData

/-- **The coordinates are adapted to the rays**: `dφ_x (ray x)` is a positive real number. -/
def Marked (𝒪 : OrbitData W J a u) (ray : X.S → E2) : Prop := ∀ x : W.Γ, ∃ r : ℝ, 0 < r ∧ X.dφ (𝒪.φ x) x.1 (ray x) = r

/-- **Two adapted systems of coordinates have the same markers.** -/
theorem Marked.angle {𝒪 𝒪' : OrbitData W J a u} {ray : X.S → E2} (h : 𝒪.Marked ray) (h' : 𝒪'.Marked ray) (x : W.Γ) : Angle (𝒪.φ x) (𝒪'.φ x) 0 := by
  obtain ⟨r, hr, e⟩ := h x
  obtain ⟨r', hr', e'⟩ := h' x
  have h1 := (𝒪.end_ x).end_.hol.dφ_change (𝒪'.end_ x).end_.hol (ray x)
  rw [e, e'] at h1
  refine ⟨r / r', div_pos hr hr', ?_⟩
  rw [Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one, Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.2 hr'.ne'), ← h1]

/-- Positive multiples of the rays give the same condition. -/
theorem Marked.congr {𝒪 : OrbitData W J a u} {ray ray' : X.S → E2} (h : 𝒪.Marked ray) (hr : ∀ x ∈ W.Γ, ∃ r : ℝ, 0 < r ∧ ray' x = r • ray x) : 𝒪.Marked ray' := fun x => by
  obtain ⟨r, h0, e⟩ := h x
  obtain ⟨r', h0', e'⟩ := hr x.1 x.2
  exact ⟨r' * r, mul_pos h0' h0, by rw [e', map_smul, e, Complex.real_smul, Complex.ofReal_mul]⟩

/-- **Adapted coordinates exist** for rays along which the map converges to the base points. The parametrizations of the orbits are the chosen ones. -/
theorem exists_marked [CompactSpace Q] (𝒪 : OrbitData W J a u) {d : WeightSelector J} {k m : ℕ} {𝔉 : OrbitFrames d k} {bp : orbits H → Q} (hb : 𝔉.IsBased bp) (hw : ∀ x : W.Γ, d.δ (some (𝒪.at_ x)) = W.w m x.1) {ray : X.S → E2} (h0 : ∀ x, ray x ≠ 0)
    (hl : ∀ x : W.Γ, X.IsDirLimit u x.1 (ray x) (bp (𝒪.at_ x))) : ∃ 𝒪' : OrbitData W J a u, 𝒪'.Uses 𝔉 m ∧ 𝒪'.P = 𝒪.P ∧ 𝒪'.ε = 𝒪.ε ∧ 𝒪'.Marked ray := by
  obtain ⟨𝒪₁, hU, hP, hε⟩ := 𝒪.exists_uses (m := m) 𝔉 hw
  have hat : ∀ x, 𝒪₁.at_ x = 𝒪.at_ x := fun x => Subtype.ext (congrFun hP x)
  have key : ∀ x : W.Γ, ∃ j : ℕ, ∃ r : ℝ, 0 < r ∧ X.dφ (expChart 0 (j * ((𝒪₁.P x).k : ℝ)⁻¹) (𝒪₁.φ x)) x.1 (ray x) = r := fun x => by
    have hh := (𝒪₁.end_ x)
    obtain ⟨r, hr, θ, hθ⟩ := hh.end_.hol.exists_dir (h0 x)
    have h1 : X.EndRep 3 (W.w 0 x.1) (𝒪₁.ε x) (𝒪₁.P x) a u (𝒪₁.φ x) (𝒪₁.c x) (𝒪₁.γ x) := ⟨hh.end_.a_cls 3 0, fun f hf => hh.end_.u_cls f hf 3 0⟩
    have h2 := (h1.isDirLimit_iff hh.sign le_rfl (W.lt 0 x.1) hh.end_.hol hr hθ).1 (hl x)
    have h3 : bp (𝒪.at_ x) = (𝒪₁.γ x).1 0 := by rw [← 𝒪₁.hψ, hU.ψ_eq, hat, hb]
    rw [h3] at h2
    have h4 : (((𝒪₁.ε x) * (𝒪₁.P x).k * θ : ℝ) : S¹) = 0 := ((𝒪₁.γ x).2.inj h2).symm
    obtain ⟨N, hN⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h4
    rw [zsmul_eq_mul, mul_one] at hN
    have hk : (0 : ℤ) < (𝒪₁.P x).k := by have := (𝒪₁.P x).k_pos; exact_mod_cast this
    have hk' : ((𝒪₁.P x).k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    obtain ⟨M, hM⟩ : ∃ M : ℤ, ((𝒪₁.P x).k : ℝ) * θ = M := by
      rcases hh.sign with h5 | h5 <;> rw [h5] at hN
      · exact ⟨N, by rw [hN]; ring⟩
      · exact ⟨-N, by push_cast; rw [hN]; ring⟩
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg M hk.ne')
    have h6 : (M : ℝ) = (𝒪₁.P x).k * ((M / (𝒪₁.P x).k : ℤ) : ℝ) + j := by
      have := Int.mul_ediv_add_emod M (𝒪₁.P x).k
      rw [hj] at this
      exact_mod_cast this.symm
    refine ⟨j, r, hr, ?_⟩
    refine ((hh.end_.hol.mulChart _).2 _).trans ?_
    rw [hθ, Units.val_mk0, cylNum, ← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add]
    have h7 : θ = j * ((𝒪₁.P x).k : ℝ)⁻¹ + ((M / (𝒪₁.P x).k : ℤ) : ℝ) := by field_simp; linarith
    have h8 : Complex.exp (2 * Real.pi * (((0 : ℝ) : ℂ) + ((j * ((𝒪₁.P x).k : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I) + -2 * Real.pi * θ * Complex.I) = 1 := by
      refine Complex.exp_eq_one_iff.2 ⟨-(M / (𝒪₁.P x).k), ?_⟩
      conv_lhs => rw [h7]
      push_cast; ring
    rw [h8, mul_one]
  choose j hj using key
  exact ⟨𝒪₁.turn (fun _ => 0) j, hU.turn _ _, hP, hε, hj⟩

end OrbitData

end SFT
