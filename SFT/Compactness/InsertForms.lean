import SFT.Compactness.InsertSphere
import SFT.Compactness.GluedPubForms

/-!
# The forms of the maps after the insertion of a trivial cylinder

Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 10.2.4.  A sphere is attached at a point `x` whose kind is an orbit `(P, b)`, at the depth `r_n`.  The forms at the nodal points and at the marked points of the new presentation are found from the old ones.  The proofs are ours.

* `attachFn`: functions on the nodal points of the surface with an attached sphere.
* `angleNum_scale_left`, `angleNum_scale_right`: the number of an angle does not depend on the scale of the coordinates.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric MeasureTheory
open scoped ContDiff Manifold ENNReal
open GWMemoir GWMemoir.General SFT.Orbit SFT.Compactness SFT.Filler

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT.Compactness

variable {M : ℕ}

/-! ## 1. Functions on the nodal points -/

section AttachFn

variable {X : NodalSurface M} {α : Type*}

open Classical in
/-- **A function on the nodal points of `attach X x`** with the value `b` at the point `x` of the new pair, `i` at `∞`, and `f` on the old nodal points. -/
def attachFn (x : X.S) (b i : α) (f : nodalPts X → α) (ξ : nodalPts (attach X x)) : α :=
  if ξ = nodeBase X x then b else if h : ∃ y, ξ = nodeOld x y then f h.choose else i

variable {x : X.S} (b i : α) (f : nodalPts X → α)

@[simp] theorem attachFn_base : attachFn x b i f (nodeBase X x) = b := if_pos rfl

@[simp] theorem attachFn_infty : attachFn x b i f (nodeInfty X x) = i := by
  rw [attachFn, if_neg (nodeBase_ne_infty x).symm, dif_neg]
  rintro ⟨y, h⟩; exact nodeOld_ne_infty x y h.symm

@[simp] theorem attachFn_old (y : nodalPts X) : attachFn x b i f (nodeOld x y) = f y := by
  have h : ∃ y', nodeOld x y = nodeOld x y' := ⟨y, rfl⟩
  rw [attachFn, if_neg (nodeOld_ne_base x y), dif_pos h, ← nodeOld_injective x h.choose_spec]

end AttachFn

/-! ## 2. The numbers of the angles -/

theorem dφ_scale {X : NodedSurface} {φ φ₀ : OpenPartialHomeomorph X.S ℂ} {x : X.S} {s : ℝ} (hφ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ x) (h : ∀ᶠ q in 𝓝 x, φ₀ q = (s : ℂ) * φ q) (v : E2) : X.dφ φ₀ x v = s * X.dφ φ x v := by
  have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) (fun q => (s : ℂ) * φ q) x (((ContinuousLinearMap.mul ℝ ℂ) (s : ℂ)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ x)) :=
    HasMFDerivAt.comp (g := fun z : ℂ => (s : ℂ) * z) (f := φ) x (((ContinuousLinearMap.mul ℝ ℂ) (s : ℂ)).hasFDerivAt.hasMFDerivAt) hφ.hasMFDerivAt
  have h2 : (φ₀ : X.S → ℂ) =ᶠ[𝓝 x] fun q => (s : ℂ) * φ q := h
  exact congrArg (fun L : E2 →L[ℝ] ℂ => L v) (h2.mfderiv_eq.trans h1.mfderiv)

theorem angleNum_scale_left {X : NodedSurface} {A : Set (E2 × E2)} {φ φ₀ φ' : OpenPartialHomeomorph X.S ℂ} {x y : X.S} {θ : Circle} {s : ℝ} (hs : 0 < s) (hφ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ x) (h : ∀ᶠ q in 𝓝 x, φ₀ q = (s : ℂ) * φ q)
    (hA : AngleNum X A φ₀ φ' x y θ) : AngleNum X A φ φ' x y θ := fun v w => by
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  rw [hA v w, dφ_scale hφ h]
  constructor
  · rintro ⟨ρ, hρ, h1⟩
    refine ⟨ρ / s, div_pos hρ hs, mul_left_cancel₀ hsc ?_⟩
    rw [← mul_assoc, h1]; push_cast; field_simp
  · rintro ⟨ρ, hρ, h1⟩
    refine ⟨s * ρ, mul_pos hs hρ, ?_⟩
    rw [mul_assoc, h1]; push_cast; ring

theorem angleNum_scale_right {X : NodedSurface} {A : Set (E2 × E2)} {φ φ₀ φ' : OpenPartialHomeomorph X.S ℂ} {x y : X.S} {θ : Circle} {s : ℝ} (hs : 0 < s) (hφ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ y) (h : ∀ᶠ q in 𝓝 y, φ₀ q = (s : ℂ) * φ q)
    (hA : AngleNum X A φ' φ₀ x y θ) : AngleNum X A φ' φ x y θ := fun v w => by
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  rw [hA v w, dφ_scale hφ h]
  constructor
  · rintro ⟨ρ, hρ, h1⟩
    refine ⟨ρ / s, div_pos hρ hs, mul_left_cancel₀ hsc ?_⟩
    rw [mul_left_comm, h1]; push_cast; field_simp
  · rintro ⟨ρ, hρ, h1⟩
    refine ⟨s * ρ, mul_pos hs hρ, ?_⟩
    rw [mul_left_comm, h1]; push_cast; ring

/-- Coordinates whose inverses differ by the factor `s` on the unit disc differ by this factor. -/
theorem eventually_scale {X : NodedSurface} {φ φ₀ : OpenPartialHomeomorph X.S ℂ} {x : X.S} {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (ht : ball 0 1 ⊆ φ.target) (ht₀ : ball 0 1 ⊆ φ₀.target) (hx : φ.symm 0 = x) (h : ∀ z ∈ ball (0 : ℂ) 1, φ.symm z = φ₀.symm (s * z)) :
    x ∈ φ.source ∧ ∀ᶠ q in 𝓝 x, φ₀ q = (s : ℂ) * φ q := by
  have h0 : (0 : ℂ) ∈ φ.target := ht (mem_ball_self one_pos)
  have hxs : x ∈ φ.source := hx ▸ φ.map_target h0
  have hφx : φ x = 0 := by rw [← hx, φ.right_inv h0]
  refine ⟨hxs, ?_⟩
  filter_upwards [(φ.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hxs, by rw [mem_preimage, hφx]; exact mem_ball_self one_pos⟩] with q hq
  have h1 : ‖φ q‖ < 1 := mem_ball_zero_iff.1 hq.2
  have h2 : (s : ℂ) * φ q ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    nlinarith [norm_nonneg (φ q)]
  have h3 := h _ hq.2
  rw [φ.left_inv hq.1] at h3
  rw [h3, φ₀.right_inv (ht₀ h2), ← h3]

/-! ## 3. The maps at the old special points -/

section Attach

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {k : ℕ} {H : StableHamiltonian E Q k} {N : ℕ} {Φ : Q → RN N} {Y : ℕ → NodalSurface M} [∀ n, MeasurableSpace (Y n).S]

theorem SpecialForm.cast {D : GluedSeq Y} {a : ∀ n, (Y n).S → ℝ} {u : ∀ n, (Y n).S → Q} {σ : ℕ → D.X.S → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} {x x' : D.X.S} {χ χ' : OpenPartialHomeomorph D.X.S ℂ} {κ κ' : EndKind H} {S C μ μ' : ℝ} {c m : ℕ → ℝ} {q : ℕ → Q} {c₀ m₀ c₁ m₁ : ℝ} {q₀ q₁ : Q}
    (h : SpecialForm D Φ a u σ a₀ u₀ x χ (fun _ => χ.symm) κ S C μ c m q c₀ m₀ q₀) (h1 : x' = x) (h2 : χ' = χ) (h3 : κ' = κ) (h4 : μ' = μ) (h5 : c₁ = c₀) (h6 : m₁ = m₀) (h7 : q₁ = q₀) :
    SpecialForm D Φ a u σ a₀ u₀ x' χ' (fun _ => χ'.symm) κ' S C μ' c m q c₁ m₁ q₁ := by
  subst h1 h2 h3 h4 h5 h6 h7; exact h

variable (D : GluedSeq Y) {x : D.X.S} {ψ : OpenPartialHomeomorph D.X.S ℂ} (l : SphereScale) (hx : AttachDisk D.𝒟 x ψ) (hk : ∀ n, ∀ q ∈ ψ.symm '' closedBall 0 1, (D.k n).J q = D.X.j.J q) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
  (hr2 : ∀ n, r n < 1 / 2) (hc : ∀ n, l.1 * ‖parAt x (D.c n)‖ < r n) (hr0 : Tendsto r atTop (𝓝 0)) (har : Tendsto (fun n => ‖parAt x (D.c n)‖ / r n) atTop (𝓝 0))

local notation "𝒢" => GluedSeq.attach D l hx hk r hr hr2 hc hr0 har

/-- The points of a disc at an old point `q ≠ x`. -/
theorem toY_attach_disk_inl {q : D.X.S} {φ : OpenPartialHomeomorph D.X.S ℂ} (hφ : AttachDisk (𝒢).𝒟 (Sum.inl q : D.X.S ⊕ S2) (chartInl φ)) {n : ℕ} {w : ℂ} (hw : ‖w‖ < 1)
    (hw' : ‖parAt (X := (𝒢).X) (Sum.inl q : D.X.S ⊕ S2) ((𝒢).c n)‖ < ‖w‖ ∨ parAt (X := (𝒢).X) (Sum.inl q : D.X.S ⊕ S2) ((𝒢).c n) = 0) :
    (𝒢).toY n ((chartInl φ : OpenPartialHomeomorph (D.X.S ⊕ S2) ℂ).symm w) = D.toY n (φ.symm w) :=
  toY_attach_inl D l hx hk r hr hr2 hc hr0 har (hφ.mem_dom hw hw')

/-- The points of the disc at `0` of the sphere, if the neck there is not glued. -/
theorem toY_attach_disk_zero {n : ℕ} (h0 : parAt x (D.c n) = 0) {w : ℂ} (hw : ‖w‖ < 1) :
    (𝒢).toY n ((chartInr (scl l zetaS) : OpenPartialHomeomorph (D.X.S ⊕ S2) ℂ).symm w) = D.toY n (ψ.symm (((r n / l.1 : ℝ) : ℂ) * w)) := by
  have h1 : parAt (X := (𝒢).X) (Sum.inr zeroS : D.X.S ⊕ S2) ((𝒢).c n) = 0 := by
    rw [← norm_eq_zero, norm_parAt_attach_zero, h0, norm_zero, mul_zero, zero_div]
  refine (toY_attach_inr D l hx hk r hr hr2 hc hr0 har (n := n) (p := (scl l zetaS).symm w) ((attachDisk_zero (l := l) hx).mem_dom hw (Or.inr h1))).trans (congrArg (fun z => D.toY n (ψ.symm z)) ?_)
  have h2 : zetaS ((scl l zetaS).symm w) = w / l.1 := by
    rw [scl_symm]; exact zetaS.right_inv (by rw [zetaS_target]; trivial)
  rw [h2]; push_cast; ring

theorem norm_at_old_le (n : ℕ) (y : nodalPts D.X) : ‖(D.c n).at' y‖ ≤ ‖((𝒢).c n).at' (nodeOld x y)‖ := by
  change _ ≤ ‖(attachPar x l (D.c n) (r n) (hr n) (hr2 n) (hc n)).at' (nodeOld x y)‖
  by_cases h : y.1 = x ∨ (partner y).1 = x
  · rw [attachPar_old_of x y h, norm_scale_div (hr n), le_div_iff₀ (hr n)]
    nlinarith [norm_nonneg ((D.c n).at' y), hr2 n, l.2, hr n]
  · rw [attachPar_old_of_not x y h]

theorem at_old_eq_zero (n : ℕ) (y : nodalPts D.X) : ((𝒢).c n).at' (nodeOld x y) = 0 ↔ (D.c n).at' y = 0 := by
  change (attachPar x l (D.c n) (r n) (hr n) (hr2 n) (hc n)).at' (nodeOld x y) = 0 ↔ _
  by_cases h : y.1 = x ∨ (partner y).1 = x
  · rw [attachPar_old_of x y h, div_eq_zero_iff, mul_eq_zero]
    simp [l.pos.ne', (hr n).ne']
  · rw [attachPar_old_of_not x y h]

variable {B : ∀ n, BuildingData H (NodedSurface.ofNodal (Y n))} {σ : ℕ → D.X.S → ℝ} {τ : ℕ → ℝ} {a₀ : D.X.S → ℝ} {u₀ : D.X.S → Q} {a₁ : S2 → ℝ} {u₁ : S2 → Q}

/-- **The form at an old special point `q ≠ x`.** -/
theorem SpecialForm.attach_old {a : ∀ n, (Y n).S → ℝ} {u : ∀ n, (Y n).S → Q} {κ : EndKind H} {S C μ : ℝ} {c m : ℕ → ℝ} {p : ℕ → Q} {c₀ m₀ : ℝ} {q₀ : Q} {q : D.X.S} {φ : OpenPartialHomeomorph D.X.S ℂ} (hφ : AttachDisk (𝒢).𝒟 (Sum.inl q : D.X.S ⊕ S2) (chartInl φ))
    (h : SpecialForm D Φ a u σ a₀ u₀ q φ (fun _ => φ.symm) κ S C μ c m p c₀ m₀ q₀) (hμ : 0 ≤ μ)
    (h1 : ∀ n, parAt q (D.c n) ≠ 0 → parAt (X := (𝒢).X) (Sum.inl q : D.X.S ⊕ S2) ((𝒢).c n) ≠ 0 ∧ ‖parAt q (D.c n)‖ ≤ ‖parAt (X := (𝒢).X) (Sum.inl q : D.X.S ⊕ S2) ((𝒢).c n)‖)
    (h2 : Tendsto (fun n => ‖parAt (X := (𝒢).X) (Sum.inl q : D.X.S ⊕ S2) ((𝒢).c n)‖) atTop (𝓝 0)) :
    SpecialForm (𝒢) Φ a u (fun n => (Sum.elim (σ n) fun _ => τ n : D.X.S ⊕ S2 → ℝ)) (Sum.elim a₀ a₁ : D.X.S ⊕ S2 → ℝ) (Sum.elim u₀ u₁ : D.X.S ⊕ S2 → Q) (Sum.inl q : D.X.S ⊕ S2) (chartInl φ) (fun _ => (chartInl φ : OpenPartialHomeomorph (D.X.S ⊕ S2) ℂ).symm) κ (max S 0) (max C 0 * Real.exp (4 * μ)) μ c m p c₀ m₀ q₀ :=
  SpecialForm.of_shrink (D' := 𝒢) h hμ (fun _ => rfl) h1 h2 (fun _ _ hw hw1 => toY_attach_disk_inl D l hx hk r hr hr2 hc hr0 har hφ hw1 (Or.inl hw)) (fun _ => rfl) (fun _ => rfl) fun _ => rfl

end Attach

end SFT.Compactness
