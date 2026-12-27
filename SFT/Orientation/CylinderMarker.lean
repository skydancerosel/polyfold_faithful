import SFT.Orientation.CylinderPoints
import SFT.Orientation.CentreMarker

/-!
# Trivial cylinders over bad orbits: the two markers

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8 and 1.9; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4.

At a puncture over a bad orbit the orientation `mapOr` changes its sign when the marker is turned by `1/κ`. So for a trivial cylinder over a bad orbit it depends on the two markers together. If they lie on one line `t = const` of the cylinder, the cylinder counts `+1`, as over a good orbit.

* `OrbitData.IsAligned`: the markers at the two punctures lie on one line `t = const`;
* `NodedSurface.IsCylCoord.exists_int_angle`: two aligned pairs of markers on one cylinder differ by angles with an integral sum;
* **`exists_mapOr_eq_isCylinder_sgn`**: the change to the coordinates of the cylinder gives the sign `(-1)^t`; `t` is even if the orbit is good or if the markers are aligned;
* **`exists_constrOr_eq_sgn_cyl`**: one trivial cylinder with one constraint point has the orientation `(-1)^t (1 ⊗ 1*)`, over every orbit; `exists_constrOr_eq_unitOr_cyl_of_aligned`: it is `1 ⊗ 1*` if the markers are aligned over a bad orbit;
* `OrbitData.IsAligned.restr`: the condition passes to a part of the surface; `OrbitData.isAligned_of_marked`: it holds for rays which lie on one line.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric TopologicalSpace Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

open NodedSurface EndSystem EndSystem.EndBundle EndSystem.Partition SFT.Orientation

/-! ## 1. Markers on one line -/

/-- If the rotation by the angle `x` is a positive number, `x` is an integer. -/
theorem exists_int_of_exp_eq {x r : ℝ} (hr : 0 < r) (h : Complex.exp (-2 * Real.pi * (x * Complex.I)) = r) : ∃ N : ℤ, x = N := by
  have h1 : ‖Complex.exp (-2 * Real.pi * (x * Complex.I))‖ = 1 := by
    rw [show -2 * (Real.pi : ℂ) * (x * Complex.I) = ((-2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [h, Complex.norm_real, Real.norm_of_nonneg hr.le] at h1
  rw [h1, Complex.ofReal_one] at h
  obtain ⟨N, hN⟩ := Complex.exp_eq_one_iff.1 h
  refine ⟨-N, ?_⟩
  have h2 := congrArg Complex.im hN
  have h3 : -2 * Real.pi * x = N * (2 * Real.pi) := by simpa [Complex.mul_im, Complex.mul_re] using h2
  have := Real.pi_pos
  have h4 : 2 * Real.pi * (x + N) = 0 := by linear_combination -h3
  push_cast
  linarith [(mul_eq_zero.1 h4).resolve_left (by positivity)]

/-- **Two aligned pairs of markers.** Let `φ`, `1/φ` and `ψ`, `1/ψ` be coordinates of one cylinder. If the coordinates `f`, `g` at the two punctures have the angles `ϑ`, `-ϑ` to `φ`, `1/φ`, and `α`, `β` to `ψ`, `1/ψ`, then `α + β` is an integer. -/
theorem NodedSurface.IsCylCoord.exists_int_angle {X : NodedSurface} {z z' : X.S} {f g φ φ' ψ ψ' : OpenPartialHomeomorph X.S ℂ} (h : X.IsCylCoord z z' φ φ') (h' : X.IsCylCoord z z' ψ ψ') (hf : X.IsHolChart f z) (hg : X.IsHolChart g z') {ϑ α β : ℝ}
    (h1 : Angle f φ ϑ) (h2 : Angle g φ' (-ϑ)) (h3 : Angle f ψ α) (h4 : Angle g ψ' β) : ∃ N : ℤ, α + β = N := by
  obtain ⟨μ, hμ, m1, m2⟩ := h.change h'
  obtain ⟨v, hv⟩ := h'.pos.dφ_surjective 1
  obtain ⟨w, hw⟩ := h'.neg.dφ_surjective 1
  have k1 : deriv (fun w => f (ψ.symm w)) 0 = deriv (fun w => f (φ.symm w)) 0 * μ := by
    have a1 := hf.dφ_change h.pos v
    have a2 := hf.dφ_change h'.pos v
    rw [m1, hv, mul_one] at a1
    rw [hv, mul_one] at a2
    exact a2.symm.trans a1
  have k2 : deriv (fun w => g (ψ'.symm w)) 0 = deriv (fun w => g (φ'.symm w)) 0 * μ⁻¹ := by
    have a1 := hg.dφ_change h.neg w
    have a2 := hg.dφ_change h'.neg w
    rw [m2, hw, mul_one] at a1
    rw [hw, mul_one] at a2
    exact a2.symm.trans a1
  obtain ⟨r1, p1, e1⟩ := h1
  obtain ⟨r2, p2, e2⟩ := h2
  obtain ⟨r3, p3, e3⟩ := h3
  obtain ⟨r4, p4, e4⟩ := h4
  rw [e3, e1] at k1
  rw [e4, e2] at k2
  have k3 : (r3 * r4 : ℂ) * Complex.exp (-2 * Real.pi * (((α + β : ℝ) : ℂ) * Complex.I)) = r1 * r2 := by
    have c1 : Complex.exp (-2 * Real.pi * (((α + β : ℝ) : ℂ) * Complex.I)) = Complex.exp (-2 * Real.pi * (α * Complex.I)) * Complex.exp (-2 * Real.pi * (β * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have c2 : Complex.exp (-2 * Real.pi * (ϑ * Complex.I)) * Complex.exp (-2 * Real.pi * (((-ϑ : ℝ) : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
    calc (r3 * r4 : ℂ) * Complex.exp (-2 * Real.pi * (((α + β : ℝ) : ℂ) * Complex.I)) = (r3 * Complex.exp (-2 * Real.pi * (α * Complex.I))) * (r4 * Complex.exp (-2 * Real.pi * (β * Complex.I))) := by rw [c1]; ring
      _ = (r1 * r2) * (Complex.exp (-2 * Real.pi * (ϑ * Complex.I)) * Complex.exp (-2 * Real.pi * (((-ϑ : ℝ) : ℂ) * Complex.I))) * (μ * μ⁻¹) := by rw [k1, k2]; ring
      _ = r1 * r2 := by rw [c2, mul_inv_cancel₀ hμ, mul_one, mul_one]
  refine exists_int_of_exp_eq (r := r1 * r2 / (r3 * r4)) (div_pos (mul_pos p1 p2) (mul_pos p3 p4)) ?_
  have n3 : (r3 * r4 : ℂ) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 p3.ne') (Complex.ofReal_ne_zero.2 p4.ne')
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, eq_div_iff n3, mul_comm]
  exact k3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {a : X.S → ℝ} {u : X.S → Q}

namespace OrbitData

/-- **The markers at the punctures `p` and `n'` of a cylinder lie on one line `t = const`**: in some coordinates `φ`, `1/φ` of the cylinder the coordinates of `𝒪` have the angles `ϑ` and `-ϑ`. -/
def IsAligned (𝒪 : OrbitData W J a u) (p n' : W.Γ) : Prop := ∃ φ φ', X.IsCylCoord p.1 n'.1 φ φ' ∧ ∃ ϑ : ℝ, Angle (𝒪.φ p) φ ϑ ∧ Angle (𝒪.φ n') φ' (-ϑ)

/-- The coordinates `φ`, `1/φ` themselves are aligned. -/
theorem IsCylinder.isAligned {𝒪 : OrbitData W J a u} {p n' : W.Γ} (hC : 𝒪.IsCylinder p n') : 𝒪.IsAligned p n' := by
  have key : ∀ φ : OpenPartialHomeomorph X.S ℂ, φ.target = univ → Angle φ φ 0 := fun φ hφ => ⟨1, one_pos, by
    rw [show (fun w => φ (φ.symm w)) = fun w => w from funext fun w => φ.right_inv (hφ ▸ mem_univ w)]
    simp⟩
  exact ⟨_, _, hC.coord, 0, key _ hC.coord.target, by rw [neg_zero]; exact key _ hC.coord.target'⟩

/-- **Rays on one line.** If the coordinates are adapted to the rays, and the rays at `p` and `n'` lie on one line `t = const` of the cylinder, the markers are aligned. -/
theorem isAligned_of_marked {𝒪 : OrbitData W J a u} {ray : X.S → E2} (hm : 𝒪.Marked ray) {p n' : W.Γ} (h : (ray n'.1, ray p.1) ∈ X.cylAngle n'.1 p.1) : 𝒪.IsAligned p n' := by
  obtain ⟨φ, φ', hc, s, hs, e⟩ := h
  obtain ⟨r, hr, e1⟩ := hm p
  obtain ⟨r', hr', e2⟩ := hm n'
  rw [(𝒪.end_ p).end_.hol.dφ_change hc.pos] at e1
  rw [(𝒪.end_ n').end_.hol.dφ_change hc.neg] at e2
  change X.dφ φ' n'.1 (ray n'.1) * X.dφ φ p.1 (ray p.1) = s * 1 at e
  rw [mul_one] at e
  set A := X.dφ φ p.1 (ray p.1)
  set B := X.dφ φ' n'.1 (ray n'.1)
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hA : A ≠ 0 := fun h0 => hs' (by rw [← e, h0, mul_zero])
  have hB : B ≠ 0 := fun h0 => hs' (by rw [← e, h0, zero_mul])
  have hA' : (‖A‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hA)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have pA : (‖A‖ : ℂ) * Complex.exp (A.arg * Complex.I) = A := Complex.norm_mul_exp_arg_mul_I A
  have c : Complex.exp (-2 * Real.pi * (((A.arg / (2 * Real.pi) : ℝ) : ℂ) * Complex.I)) * Complex.exp (A.arg * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; field_simp; ring
  have c' : Complex.exp (-2 * Real.pi * (((-(A.arg / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I)) = Complex.exp (A.arg * Complex.I) := by
    congr 1; push_cast; field_simp
  refine ⟨φ, φ', hc, A.arg / (2 * Real.pi), ⟨r / ‖A‖, div_pos hr (norm_pos_iff.2 hA), ?_⟩, ⟨r' * ‖A‖ / s, div_pos (mul_pos hr' (norm_pos_iff.2 hA)) hs, ?_⟩⟩
  · refine mul_right_cancel₀ hA (e1.trans ?_)
    calc (r : ℂ) = r / ‖A‖ * ‖A‖ * 1 := by rw [div_mul_cancel₀ _ hA', mul_one]
      _ = r / ‖A‖ * ‖A‖ * (Complex.exp (-2 * Real.pi * (((A.arg / (2 * Real.pi) : ℝ) : ℂ) * Complex.I)) * Complex.exp (A.arg * Complex.I)) := by rw [c]
      _ = ((r / ‖A‖ : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * (((A.arg / (2 * Real.pi) : ℝ) : ℂ) * Complex.I)) * (‖A‖ * Complex.exp (A.arg * Complex.I)) := by rw [Complex.ofReal_div r]; ring
      _ = _ := by rw [pA]
  · refine mul_right_cancel₀ hB (e2.trans ?_)
    calc (r' : ℂ) = r' / s * (B * A) := by rw [e, div_mul_cancel₀ _ hs']
      _ = r' / s * (B * (‖A‖ * Complex.exp (A.arg * Complex.I))) := by rw [pA]
      _ = ((r' * ‖A‖ / s : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * (((-(A.arg / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I)) * B := by rw [c', Complex.ofReal_div, Complex.ofReal_mul]; ring

end OrbitData

/-! ## 2. The orientation `mapOr` -/

section Coord

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {𝒜 : Ambient J Φ} {h : W.IsSmoothCylMap J.Jtilde a u}
  {ℓ m : ℕ} {hℓ : 2 ≤ ℓ} {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} [Fintype W.Γ] [DecidableEq W.Γ] {l : List W.Γ} (hl : l.Nodup) (hl' : ∀ x, x ∈ l)

/-- **The coordinates of the cylinder, over every orbit.** Let the map be `(T s + c, γ(k t))` in coordinates `φ`, `1/φ`. For all data `𝒪` at the two punctures which use `𝔉` there are data `𝒪'` with `𝒪'.IsCylinder`, and `mapOr` changes by `(-1)^t`. If the orbit is good, or if the markers of `𝒪` lie on one line, `t` is even. -/
theorem exists_mapOr_eq_isCylinder_sgn {𝒪 : OrbitData W J a u} (hU : 𝒪.Uses 𝔉 m) {p n' : W.Γ} {φ φ' : OpenPartialHomeomorph X.S ℂ} (hconn : connectedComponent p.1 = univ) (hc : X.IsCylCoord p.1 n'.1 φ φ') (hpts : ∀ y ∈ W.pts, y = p.1 ∨ y = n'.1) (hne : p ≠ n')
    {γ : EmbeddedLoop E Q} (hγ : γ ∈ (𝒪.P p).reps) {c : ℝ} (h1 : ∀ q, a (X.polar φ q) = (𝒪.P p).T * q.1 + c) (h2 : ∀ q : ℝ × ℝ, u (X.polar φ q) = γ.1 (((𝒪.P p).k * q.2 : ℝ) : S¹)) (hw : ∀ m, W.w m p.1 = W.w m n'.1) :
    ∃ (𝒪' : OrbitData W J a u) (_ : 𝒪'.IsCylinder p n') (hU' : 𝒪'.Uses 𝔉 m) (t : ℕ), 𝒪'.P = 𝒪.P ∧ mapOr 𝒜 h hℓ hU' hl hl' = sgn t (mapOr 𝒜 h hℓ hU hl hl') ∧ (¬ IsBad H (𝒪.P p) → Even t) ∧ (𝒪.IsAligned p n' → Even t) := by
  classical
  obtain ⟨𝒪', hC, hU', hP⟩ := OrbitData.exists_isCylinder hU hconn hc hpts hne hγ h1 h2 hw
  obtain ⟨j, hj, e⟩ := exists_mapOr_eq (𝒜 := 𝒜) (h := h) (hℓ := hℓ) hl hl' hU hU'
  have hPn : 𝒪.P n' = 𝒪.P p := by rw [← congrFun hP, hC.P_eq, congrFun hP]
  have hs : ∑ x, (j x : ZMod 2) * (if IsBad H (𝒪.P x) then 1 else 0) = ((if IsBad H (𝒪.P p) then j p + j n' else 0 : ℕ) : ZMod 2) := by
    rw [show (Finset.univ : Finset W.Γ) = {p, n'} from Finset.ext fun x => by simpa using hC.all x, Finset.sum_pair hne, hPn]
    split_ifs
    · push_cast; ring
    · simp
  refine ⟨𝒪', hC, hU', _, hP, e.trans ((congrArg (fun s => sgZ s _) hs).trans (sgZ_cast _ _)), fun hg => by rw [if_neg hg]; exact Even.zero, fun ha => ?_⟩
  split_ifs with hb
  · obtain ⟨ψ, ψ', k0, ϑ, k1, k2⟩ := ha
    have a1 := hj p
    have a2 := hj n'
    rw [hPn] at a2
    obtain ⟨N, hN⟩ := k0.exists_int_angle hC.coord (𝒪.end_ p).end_.hol (𝒪.end_ n').end_.hol k1 k2 a1 a2
    have hk : ((𝒪.P p).k : ℝ) ≠ 0 := by exact_mod_cast (𝒪.P p).k_pos.ne'
    have h3 : ((j p + j n' : ℕ) : ℝ) = N * (𝒪.P p).k := by
      push_cast
      rw [← hN]
      field_simp
    have h4 : ((j p + j n' : ℕ) : ℤ) = N * ((𝒪.P p).k : ℤ) := by exact_mod_cast h3
    have h5 : Even ((𝒪.P p).k : ℤ) := by exact_mod_cast hb.1
    have h6 : Even ((j p + j n' : ℕ) : ℤ) := h4 ▸ h5.mul_left N
    exact_mod_cast h6
  · exact Even.zero

end Coord

/-! ## 3. One cylinder with one constraint point -/

section One

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) (h : W.IsSmoothCylMap J.Jtilde a u) [Fintype W.Γ] [DecidableEq W.Γ] {ℓ m : ℕ} {hℓ : 2 ≤ ℓ} {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} {𝒪 : OrbitData W J a u} (hU : 𝒪.Uses 𝔉 m) (D₀ : PunctChoice W J a u)

/-- **A trivial cylinder with one constraint point, over every orbit.** The hypotheses are those of `exists_constrOr_eq_unitOr_cyl`, without a condition on the orbit. The operator on the kernel of the constraint is an isomorphism, and its orientation is `(-1)^t (1 ⊗ 1*)`, where `t` is even if the orbit is good or if the markers of `𝒪` at the two punctures lie on one line. -/
theorem exists_constrOr_eq_sgn_cyl (hk : 2 ≤ ℓ + m) {p n' : W.Γ} (hl : [p, n'].Nodup) (hl' : ∀ x, x ∈ [p, n']) {φ φ' : OpenPartialHomeomorph X.S ℂ} (hconn : connectedComponent p.1 = univ) (hc : X.IsCylCoord p.1 n'.1 φ φ') (hpts : ∀ y ∈ W.pts, y = p.1 ∨ y = n'.1)
    {γ : EmbeddedLoop E Q} (hγ : γ ∈ (𝒪.P p).reps) {c₀ : ℝ} (h1 : ∀ q, a (X.polar φ q) = (𝒪.P p).T * q.1 + c₀) (h2 : ∀ q : ℝ × ℝ, u (X.polar φ q) = γ.1 (((𝒪.P p).k * q.2 : ℝ) : S¹)) (hw : ∀ m, W.w m p.1 = W.w m n'.1)
    {N V X₁ : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [Subsingleton V] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    {JV : V →L[ℝ] V} (hJV : ∀ v, JV (JV v) = -v) (B : V →L[ℝ] (mapBundle 𝒜 h).sp ℓ hℓ m) {z : X.S} (hz : z ∉ W.pts) (Λ : ℝ × (ι → ℝ) →L[ℝ] N) (T : E2 ≃L[ℝ] N) (hT : ∀ v, T v = Λ (X.d (ambMap Φ a u) z v))
    {e : (V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) →L[ℝ] N} (he : ∀ w, e w = Λ (fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ z w.2)) (c : ConstraintCut e X₁) :
    ∃ t : ℕ, (¬ IsBad H (𝒪.P p) → Even t) ∧ (𝒪.IsAligned p n' → Even t) ∧ ∃ hI : IsIso (c.op B (floorMapOp 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m)),
      constrOr c B (vcx hJV) (conjOr T (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv T) (vcx (GWMemoir.General.J_J X.j z))) (floorConstOr 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m (mapOr 𝒜 h hℓ hU hl hl')) = sgn t (unitOr hI) := by
  have hne : p ≠ n' := by simpa using hl
  obtain ⟨𝒪', hC, hU', t, hP, eO, t1, t2⟩ := exists_mapOr_eq_isCylinder_sgn (𝒜 := 𝒜) (h := h) (hℓ := hℓ) hl hl' hU hconn hc hpts hne hγ h1 h2 hw
  have z1 : z ∈ φ.source := by
    rw [hc.source, hconn]
    exact ⟨mem_univ _, fun e => hz (e ▸ Or.inl n'.2)⟩
  obtain ⟨A, a1, a2⟩ := exists_cylPlane (𝒜 := 𝒜) h hc.pos hc.target (𝒪.end_ p).reeb hγ h1 h2 z1 (fun e => hz (e ▸ Or.inl p.2)) hz
  have hν : conjOr T (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv T) (vcx (GWMemoir.General.J_J X.j z)) = conjOr (A.trans T) (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv _) (vcx SFT.Fredholm.iStr.sq) := by
    rw [← conjOr_vcx SFT.Fredholm.iStr.sq (GWMemoir.General.J_J X.j z) A a1 (zK_equiv A)]
    exact conjOr_conjOr_congr _ _ _ (fun _ => rfl) (fun _ => rfl) _
  have eO' : mapOr 𝒜 h hℓ hU hl hl' = sgn t (mapOr 𝒜 h hℓ hU' hl hl') := by
    rw [eO, sgn_sgn]; exact (sgn_of_even ⟨t, rfl⟩ _).symm
  obtain ⟨hI, k⟩ := hC.constrOr_eq_unitOr D₀ hU' hk hJV B hz Λ (A.trans T) (fun ζ => (hT _).trans (congrArg Λ (a2 ζ))) he c
  refine ⟨t, t1, t2, hI, ?_⟩
  rw [hν, eO', floorConstOr_sgn, constrOr_sgn]
  exact congrArg (sgn t) k

/-- **A trivial cylinder with one constraint point counts `+1`**, over every orbit, if over a bad orbit the two markers lie on one line `t = const`. -/
theorem exists_constrOr_eq_unitOr_cyl_of_aligned (hk : 2 ≤ ℓ + m) {p n' : W.Γ} (hl : [p, n'].Nodup) (hl' : ∀ x, x ∈ [p, n']) {φ φ' : OpenPartialHomeomorph X.S ℂ} (hconn : connectedComponent p.1 = univ) (hc : X.IsCylCoord p.1 n'.1 φ φ') (hpts : ∀ y ∈ W.pts, y = p.1 ∨ y = n'.1)
    {γ : EmbeddedLoop E Q} (hγ : γ ∈ (𝒪.P p).reps) {c₀ : ℝ} (h1 : ∀ q, a (X.polar φ q) = (𝒪.P p).T * q.1 + c₀) (h2 : ∀ q : ℝ × ℝ, u (X.polar φ q) = γ.1 (((𝒪.P p).k * q.2 : ℝ) : S¹)) (hw : ∀ m, W.w m p.1 = W.w m n'.1) (hm : IsBad H (𝒪.P p) → 𝒪.IsAligned p n')
    {N V X₁ : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N] [CompleteSpace N] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V] [Subsingleton V] [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
    {JV : V →L[ℝ] V} (hJV : ∀ v, JV (JV v) = -v) (B : V →L[ℝ] (mapBundle 𝒜 h).sp ℓ hℓ m) {z : X.S} (hz : z ∉ W.pts) (Λ : ℝ × (ι → ℝ) →L[ℝ] N) (T : E2 ≃L[ℝ] N) (hT : ∀ v, T v = Λ (X.d (ambMap Φ a u) z v))
    {e : (V × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ) →L[ℝ] N} (he : ∀ w, e w = Λ (fullEv m (isMatched_mapBundle 𝒜 h) (D₀.fields 𝒜 h) hℓ z w.2)) (c : ConstraintCut e X₁) :
    ∃ hI : IsIso (c.op B (floorMapOp 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m)),
      constrOr c B (vcx hJV) (conjOr T (ContinuousLinearEquiv.refl ℝ PUnit.{1}) (zK_equiv T) (vcx (GWMemoir.General.J_J X.j z))) (floorConstOr 𝒜 h 𝒪.hasOrbitEnds D₀ hℓ m (mapOr 𝒜 h hℓ hU hl hl')) = unitOr hI := by
  obtain ⟨t, t1, t2, hI, k⟩ := exists_constrOr_eq_sgn_cyl 𝒜 h hU D₀ hk hl hl' hconn hc hpts hγ h1 h2 hw hJV B hz Λ T hT he c
  exact ⟨hI, k.trans (sgn_of_even ((em (IsBad H (𝒪.P p))).elim (fun hb => t2 (hm hb)) t1) _)⟩

end One

end SFT
