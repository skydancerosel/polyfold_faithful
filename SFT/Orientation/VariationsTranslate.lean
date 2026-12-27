import SFT.Orientation.FloorIndep
import SFT.Orientation.FloorFlow
import SFT.Orientation.CentreFloor
import SFT.Building.DropCylinderChain

/-!
# The translation of an orbit cylinder as a holomorphic vector field

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §3.1 (trivial cylinders), §18.3; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `(a, u) = (T s + c, γ(t))` on a sphere with two punctures, in coordinates `e^{-2π(s+it)}`. The vector field `(r / T) ∂_s` is holomorphic, extends by `0` over the punctures, and `T(a,u)` takes it to the shift `(r, 0)`.
So a shift of the map on a trivial cylinder is a variation of the parametrization.

* `polarField`: the vector field `κ ∂_s`; `smooth_dbar_of_linear`: a field which is linear in a holomorphic chart at every point is smooth and holomorphic.
* **`exists_translField`**: a holomorphic field `F` with `T(a,u) F = (r, 0)` on the trivial cylinders, which is `0` on the other components and at the punctures.
* **`IsRelated.change_shift`**: if `w₂` is related to `w₁` with one value of `t`, then with every value. `t` is the part of the shift which is left out on the trivial cylinders.
* `HasStdCyls`, `ChartData.hasStdCyls`: the condition on the trivial cylinders; it holds for the building at the centre of a chart, if its trivial cylinders are orbit cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open EndSystem.EndBundle SFT.Orientation NodedSurface

/-! ## 1. The field on one sphere -/

section Field

variable {X : NodedSurface}

/-- **A field which is linear in a holomorphic chart at every point** is smooth and holomorphic. -/
theorem smooth_dbar_of_linear {F : X.S → E2} (h : ∀ x, ∃ φ : OpenPartialHomeomorph X.S ℂ, HolChart X.j φ ∧ x ∈ φ.source ∧ ∃ c : ℂ, ∀ᶠ y in 𝓝 x, readVF φ F y = c * φ y) :
    SmoothVectorField F ∧ IsDbar X.j F (0 : Omega01 X.j).val := by
  rcases isEmpty_or_nonempty X.S with hX | hX
  · exact ⟨fun x => hX.elim x, fun _ _ x => hX.elim x⟩
  have h1 : SmoothVectorField F := smoothVectorField_of_read fun x => by
    obtain ⟨φ, hφ, hx, c, hc⟩ := h x
    refine ⟨φ, hφ.smoothChart, hx, ?_⟩
    have hs : ∀ᶠ w in 𝓝 (φ x), readV φ F w = c * w := by
      have ht := φ.map_source hx
      have h2 := φ.continuousAt_symm ht
      rw [ContinuousAt, φ.left_inv hx] at h2
      filter_upwards [h2.eventually hc, φ.open_target.mem_nhds ht] with w hw hw'
      exact hw.trans (by rw [φ.right_inv hw'])
    exact (contDiffAt_const.mul contDiffAt_id).congr_of_eventuallyEq hs
  refine ⟨h1, isDbar_of_charts (X := X.conn) h1 fun (x : X.S) => ?_⟩
  obtain ⟨φ, hφ, hx, c, hc⟩ := h x
  refine ⟨φ, hφ, hx, fun v => ?_⟩
  have h3 : ∀ v, dC (readVF φ F) x v = c * dC φ x v := fun v => by
    have a1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ x (dC φ x) := ((hφ.smooth x hx).mdifferentiableAt (by simp)).hasMFDerivAt
    have a2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => c * w) (φ x) ((ContinuousLinearMap.mul ℝ ℂ) c) := ((ContinuousLinearMap.mul ℝ ℂ) c).hasFDerivAt.hasMFDerivAt
    have a3 := (a2.comp x a1).congr_of_eventuallyEq (f₁ := readVF φ F) hc
    exact congrArg (fun L : E2 →L[ℝ] ℂ => L v) a3.mfderiv
  have h4 : dC φ x (X.j.J x v) = Complex.I * dC φ x v := hφ.holo x hx v
  change 2 * dC φ x (0 : E2) = dC (readVF φ F) x v + Complex.I * dC (readVF φ F) x (X.j.J x v)
  rw [h3, h3, h4, map_zero]
  linear_combination (-(c * dC φ x v)) * Complex.I_mul_I

open Classical in
/-- **The vector field `κ ∂_s`** of the coordinate `φ`, extended by `0`. -/
def polarField (φ : OpenPartialHomeomorph X.S ℂ) (κ : ℝ) (y : X.S) : E2 := if y ∈ φ.source then κ • X.ds φ y else 0

variable {z z' : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ}

theorem polarField_mem (κ : ℝ) {y : X.S} (hy : y ∈ φ.source) : polarField φ κ y = κ • X.ds φ y := if_pos hy
theorem polarField_notMem (κ : ℝ) {y : X.S} (hy : y ∉ φ.source) : polarField φ κ y = 0 := if_neg hy

theorem readVF_polarField (hφ : X.IsHolChart φ z) (κ : ℝ) {y : X.S} (hy : y ∈ φ.source) : readVF φ (polarField φ κ) y = (-2 * Real.pi * κ : ℂ) * φ y := by
  have h1 : dC φ y (X.ds φ y) = -2 * Real.pi * φ y := (holChart_of hφ).smoothChart.dc_dci hy _
  have h2 : dC φ y (κ • X.ds φ y) = κ • dC φ y (X.ds φ y) := map_smul (dC φ y) κ _
  rw [readVF, polarField_mem κ hy, h2, h1, Complex.real_smul]; ring

/-- At the other puncture `κ ∂_s` has the coordinate `2π κ φ'`. -/
theorem readVF_polarField' (h : X.IsCylCoord z z' φ φ') (κ : ℝ) {y : X.S} (hy : y ∈ φ'.source) : readVF φ' (polarField φ κ) y = (2 * Real.pi * κ : ℂ) * φ' y := by
  by_cases h0 : φ' y = 0
  · have e : y = z' := by rw [← h.symm_zero', ← h0, φ'.left_inv hy]
    have e1 : y ∉ φ.source := by rw [h.source, e]; exact fun hh => hh.2 rfl
    have e2 : dC φ' y (0 : E2) = 0 := map_zero _
    rw [readVF, polarField_notMem κ e1, h0, mul_zero, e2]
  have ht : ∀ w, w ∈ φ.target := fun w => h.target ▸ mem_univ w
  have e1 : y = φ.symm (φ' y)⁻¹ := by rw [← h.inv _ h0, φ'.left_inv hy]
  have hs : y ∈ φ.source := by rw [e1]; exact φ.map_target (ht _)
  have e2 : φ y = (φ' y)⁻¹ := by conv_lhs => rw [e1]
                                 exact φ.right_inv (ht _)
  have e3 : φ y ≠ 0 := by rw [e2]; exact inv_ne_zero h0
  -- `φ' = 1/φ`
  have e4 : ∀ᶠ x in 𝓝 y, φ' x = (φ x)⁻¹ := by
    filter_upwards [φ.open_source.mem_nhds hs, (φ.continuousAt hs).eventually_ne e3] with x hx hx0
    have k : φ'.symm (φ x)⁻¹ = x := by rw [h.inv _ (inv_ne_zero hx0), inv_inv, φ.left_inv hx]
    conv_lhs => rw [← k]
    exact φ'.right_inv (h.target' ▸ mem_univ _)
  have a1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) φ y (dC φ y) := h.pos.hasMFDerivAt hs
  have a2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => w⁻¹) (φ y) ((ContinuousLinearMap.toSpanSingleton ℂ (-((φ y) ^ 2)⁻¹)).restrictScalars ℝ) :=
    ((hasDerivAt_inv e3).hasFDerivAt.restrictScalars ℝ).hasMFDerivAt
  have a3 := (a2.comp y a1).congr_of_eventuallyEq (f₁ := φ') e4
  have a4 : ∀ v, dC φ' y v = dC φ y v * -((φ y) ^ 2)⁻¹ := fun v => congrArg (fun L : E2 →L[ℝ] ℂ => L v) a3.mfderiv
  have a5 := readVF_polarField h.pos κ hs
  rw [readVF] at a5
  rw [readVF, a4, a5, e2]
  field_simp

/-- **The field `κ ∂_s` is smooth and holomorphic**, and `0` at the punctures and on the other components. -/
theorem polarField_linear (h : X.IsCylCoord z z' φ φ') (κ : ℝ) (x : X.S) : ∃ ψ : OpenPartialHomeomorph X.S ℂ, HolChart X.j ψ ∧ x ∈ ψ.source ∧ ∃ c : ℂ, ∀ᶠ y in 𝓝 x, readVF ψ (polarField φ κ) y = c * ψ y := by
  by_cases hx : x ∈ φ.source
  · exact ⟨φ, holChart_of h.pos, hx, _, by filter_upwards [φ.open_source.mem_nhds hx] with y hy using readVF_polarField h.pos κ hy⟩
  by_cases hx' : x = z'
  · subst hx'
    exact ⟨φ', holChart_of h.neg, h.neg.1, _, by filter_upwards [φ'.open_source.mem_nhds h.neg.1] with y hy using readVF_polarField' h κ hy⟩
  haveI : Nonempty X.S := ⟨x⟩
  haveI : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  obtain ⟨ψ, h1, h2⟩ := exists_holChart X.conn X.j x
  have h3 : x ∉ connectedComponent z := fun hc => hx (h.source ▸ ⟨hc, hx'⟩)
  refine ⟨ψ, h1, h2, 0, ?_⟩
  filter_upwards [isClosed_connectedComponent.isOpen_compl.mem_nhds h3] with y hy
  have e2 : dC ψ y (0 : E2) = 0 := map_zero _
  have e3 : polarField φ κ y = 0 := polarField_notMem κ fun hh => hy (h.source ▸ hh).1
  change dC ψ y (polarField φ κ y) = 0 * ψ y
  rw [e3, zero_mul, e2]

end Field

/-! ## 2. The field on all trivial cylinders -/

section Map

variable {X : NodedSurface}

/-- **The map is a standard cylinder on the sphere with the punctures `z, z'`**: `(T s + c, γ(t))` in the coordinates `e^{-2π(s+it)}`, `T ≠ 0`. -/
def IsStdCyl {Q : Type} (a : X.S → ℝ) (u : X.S → Q) (z z' : X.S) : Prop :=
  ∃ φ φ', X.IsCylCoord z z' φ φ' ∧ ∃ T : ℝ, T ≠ 0 ∧ ∃ (c : ℝ) (γ : ℝ → Q), ∀ p : ℝ × ℝ, a (X.polar φ p) = T * p.1 + c ∧ u (X.polar φ p) = γ p.2

theorem _root_.SFT.BuildingData.IsOrbitCyl.isStdCyl {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
    {B : BuildingData H X} {z z' : X.S} (h : B.IsOrbitCyl z z') : IsStdCyl B.a B.u z z' := by
  obtain ⟨φ, φ', hc, P, -, γ, -, c, h1⟩ := h
  exact ⟨φ, φ', hc, P.1.T, P.1.T_pos.ne', c, fun t => γ.1 ((P.1.k * t : ℝ) : AddCircle (1 : ℝ)), h1⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}
  {𝒜 : Ambient J Φ} {a : X.S → ℝ} {u : X.S → Q} {h : W.IsSmoothCylMap J.Jtilde a u} {I : Type} [Fintype I] [DecidableEq I] {𝓁 : FloorLevels W I} {Z₀ : Set X.S}

include 𝒜 h in
/-- **`T(a,u)` takes `(r / T) ∂_s` to `(r, 0)`.** -/
theorem tanField_polarField {z z' : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ} (hc : X.IsCylCoord z z' φ φ') {T c : ℝ} (hT : T ≠ 0) {γ : ℝ → Q} (hm : ∀ p : ℝ × ℝ, a (X.polar φ p) = T * p.1 + c ∧ u (X.polar φ p) = γ p.2) (r : ℝ) {y : X.S}
    (hy : y ∈ connectedComponent z) (hz : y ≠ z) (hz' : y ≠ z') (hW : y ∉ W.pts) : tanField Φ a u (polarField φ (r / T)) y = (r, 0) := by
  have hs : y ∈ φ.source := hc.source ▸ ⟨hy, hz'⟩
  have h0 : φ y ≠ 0 := fun e => hz (by rw [← hc.symm_zero, ← e, φ.left_inv hs])
  obtain ⟨p, hp⟩ := exists_expPolar_eq h0
  have ep : X.polar φ p = y := by rw [NodedSurface.polar, hp.1, φ.left_inv hs]
  have hd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ × (ι → ℝ)) (ambMap Φ a u) (X.polar φ p) := by
    rw [ep]; exact (smooth_ambMap 𝒜 (h.smooth y hW).1 (h.smooth y hW).2).mdifferentiableAt (by simp)
  have e1 := (hc.pos.fderiv_st (p := p) (hc.target ▸ mem_univ _) hd).1
  have e2 : (fun q : ℝ × ℝ => ambMap Φ a u (X.polar φ q)) = fun q => (T * q.1 + c, Φ (γ q.2)) := funext fun q => Prod.ext (hm q).1 (congrArg Φ (hm q).2)
  have hdiff : DifferentiableAt ℝ (fun q : ℝ × ℝ => ambMap Φ a u (X.polar φ q)) p := (NodedSurface.d_polar hc.pos (hc.target ▸ mem_univ _) hd).differentiableAt
  -- the derivative along `s ↦ (s, t)`
  have e3 : HasDerivAt (fun s : ℝ => ambMap Φ a u (X.polar φ (s, p.2))) (fderiv ℝ (fun q => ambMap Φ a u (X.polar φ q)) p (1, 0)) p.1 :=
    HasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × ℝ => ambMap Φ a u (X.polar φ q)) (f := fun s : ℝ => (s, p.2)) p.1 hdiff.hasFDerivAt ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have e4 : HasDerivAt (fun s : ℝ => ambMap Φ a u (X.polar φ (s, p.2))) ((T, 0) : ℝ × (ι → ℝ)) p.1 := by
    have e5 : (fun s : ℝ => ambMap Φ a u (X.polar φ (s, p.2))) = fun s => (T * s + c, Φ (γ p.2)) := funext fun s => congrFun e2 (s, p.2)
    rw [e5]
    have k : HasDerivAt (fun s : ℝ => T * s + c) T p.1 := by simpa using ((hasDerivAt_id p.1).const_mul T).add_const c
    exact k.prodMk (hasDerivAt_const p.1 _)
  have e6 := e3.unique e4
  rw [e1, ep] at e6
  have e7 : X.d (ambMap Φ a u) y ((r / T) • X.ds φ y) = (r / T) • X.d (ambMap Φ a u) y (X.ds φ y) := map_smul _ _ _
  rw [tanField, polarField_mem _ hs, e7, e6]
  exact Prod.ext (div_mul_cancel₀ r hT) (smul_zero _)

variable (𝓁 Z₀) in
/-- **The trivial cylinders are standard**: every component in `𝓁.cyl` is a standard cylinder, its punctures are points with weights, and there are no other points of `Z₀` on it. -/
def HasStdCyls (a : X.S → ℝ) (u : X.S → Q) : Prop :=
  ∀ x ∈ 𝓁.cyl, ∃ z z', x ∈ connectedComponent z ∧ z ∈ W.pts ∧ z' ∈ W.pts ∧ (∀ y ∈ Z₀, y ∈ connectedComponent z → y = z ∨ y = z') ∧ IsStdCyl a u z z'

include 𝒜 h in
/-- **The translation field**: a holomorphic field `F` with `T(a,u) F = (r, 0)` on the trivial cylinders of the floor with the shift `r`. It is `0` on the other components and at the points of `Z₀`. -/
theorem exists_translField (hO : HasStdCyls 𝓁 Z₀ a u) (r : I → ℝ) :
    ∃ F : X.S → E2, SmoothVectorField F ∧ IsDbar X.j F (0 : Omega01 X.j).val ∧ (∀ x ∈ Z₀, F x = 0) ∧ (∀ x ∉ 𝓁.cyl, F x = 0) ∧ ∀ y ∉ W.pts, tanField Φ a u F y = 𝓁.cylF ι r y := by
  haveI : LocallyConnectedSpace X.S := ChartedSpace.locallyConnectedSpace E2 X.S
  -- the field for one component
  have key : ∀ C : ConnectedComponents X.S, ∃ G : X.S → E2, (∀ x, ∃ ψ : OpenPartialHomeomorph X.S ℂ, HolChart X.j ψ ∧ x ∈ ψ.source ∧ ∃ c : ℂ, ∀ᶠ y in 𝓝 x, readVF ψ G y = c * ψ y) ∧
      ∀ y : X.S, ConnectedComponents.mk y = C → (y ∈ Z₀ → G y = 0) ∧ (y ∉ 𝓁.cyl → G y = 0) ∧ (y ∉ W.pts → tanField Φ a u G y = 𝓁.cylF ι r y) := fun C => by
    obtain ⟨x₀, rfl⟩ := ConnectedComponents.surjective_coe C
    have hmem : ∀ y : X.S, ConnectedComponents.mk y = ConnectedComponents.mk x₀ → y ∈ connectedComponent x₀ := fun y hy => by
      rw [← ConnectedComponents.coe_eq_coe.1 hy]; exact mem_connectedComponent
    have hcl : ∀ y ∈ connectedComponent x₀, (y ∈ 𝓁.cyl ↔ x₀ ∈ 𝓁.cyl) := fun y hy =>
      ⟨fun h1 => 𝓁.cyl_clopen.connectedComponent_subset h1 (connectedComponent_eq hy ▸ mem_connectedComponent), fun h1 => 𝓁.cyl_clopen.connectedComponent_subset h1 hy⟩
    by_cases hx : x₀ ∈ 𝓁.cyl
    · obtain ⟨z, z', a1, a2, a3, a4, φ, φ', hc, T, hT, c, γ, hm⟩ := hO x₀ hx
      have hcc : connectedComponent x₀ = connectedComponent z := (connectedComponent_eq a1).symm
      refine ⟨polarField φ (r (𝓁.fl x₀) / T), polarField_linear hc _, fun y hy => ⟨fun hZ => ?_, fun h1 => absurd ((hcl y (hmem y hy)).2 hx) h1, fun hW => ?_⟩⟩
      · rcases a4 y hZ (hcc ▸ hmem y hy) with rfl | rfl
        · rw [polarField_mem _ hc.pos.1, NodedSurface.ds, hc.pos.2.1, mul_zero, map_zero, smul_zero]
        · exact polarField_notMem _ (by rw [hc.source]; exact fun hh => hh.2 rfl)
      · have hfl : 𝓁.fl y = 𝓁.fl x₀ := (𝓁.clopen (𝓁.fl x₀)).connectedComponent_subset (show x₀ ∈ 𝓁.fl ⁻¹' {𝓁.fl x₀} from rfl) (hmem y hy)
        rw [tanField_polarField (𝒜 := 𝒜) (h := h) hc hT hm _ (hcc ▸ hmem y hy) (fun e : y = z => hW (e ▸ a2)) (fun e : y = z' => hW (e ▸ a3)) hW, 𝓁.cylF_mem r ((hcl y (hmem y hy)).2 hx), hfl]
    · refine ⟨fun _ => 0, fun x => ?_, fun y hy => ⟨fun _ => rfl, fun _ => rfl, fun _ => ?_⟩⟩
      · haveI : Nonempty X.S := ⟨x⟩
        obtain ⟨ψ, h1, h2⟩ := exists_holChart X.conn X.j x
        exact ⟨ψ, h1, h2, 0, Eventually.of_forall fun y => (map_zero (dC ψ y)).trans (zero_mul _).symm⟩
      · rw [𝓁.cylF_notMem r fun h1 => hx ((hcl y (hmem y hy)).1 h1)]; exact map_zero _
  choose G hG hG' using key
  have hloc : ∀ x : X.S, ∀ᶠ y in 𝓝 x, ConnectedComponents.mk y = ConnectedComponents.mk x := fun x => by
    filter_upwards [isOpen_connectedComponent.mem_nhds (mem_connectedComponent (x := x))] with y hy
    exact ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hy).symm
  obtain ⟨b1, b2⟩ := smooth_dbar_of_linear (F := fun y => G (ConnectedComponents.mk y) y) fun x => by
    obtain ⟨ψ, c1, c2, c, c3⟩ := hG (ConnectedComponents.mk x) x
    refine ⟨ψ, c1, c2, c, ?_⟩
    filter_upwards [c3, hloc x] with y hy hy'
    rw [← hy, readVF, readVF, hy']
  exact ⟨_, b1, b2, fun x hx => (hG' _ x rfl).1 hx, fun x hx => (hG' _ x rfl).2.1 hx, fun y hy => (hG' _ y rfl).2.2 hy⟩

/-! ## 3. The shift on the trivial cylinders -/

variable [Fintype W.Γ] {D₀ D₁ : PunctChoice W J a u} {ℓ : ℕ} {hℓ : 2 ≤ ℓ} {m : ℕ} {Z Z' : Set X.S} {V₁ V₂ : Type} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁] [FiniteDimensional ℝ V₁] [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] [FiniteDimensional ℝ V₂]
  {𝒱₁ : DomainVar X.j Z V₁} {𝒱₂ : DomainVar X.j Z' V₂}

/-- **The part of the shift which is left out on the trivial cylinders does not matter**, if these are standard: the shift on them is a variation of the parametrization. The elements `w₁` and `w₂` do not change. -/
theorem IsRelatedBy.change_shift (hO : HasStdCyls 𝓁 Z₀ a u) {w₁ : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w₂ : V₂ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {t : ℝ} {r : I → ℝ}
    (hr : IsRelatedBy 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 w₁ w₂ t r) (t' : ℝ) : IsRelatedBy 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 w₁ w₂ t' r := by
  obtain ⟨Y, a1, a2, a3, a4⟩ := hr
  obtain ⟨F, b1, b2, b3, -, b5⟩ := exists_translField (𝒜 := 𝒜) (h := h) hO ((t' - t) • r)
  refine ⟨fun x => Y x + F x, a1.add b1, fun x hx => (congrArg₂ (· + ·) (a2 x hx) (b3 x hx)).trans (add_zero _), ?_, fun y hy => ?_⟩
  · have e := IsDbar.add a1 b1 a3 b2
    have e0 : (fun x => ((Complex.I / 2) • (𝒱₁.A w₁.1 - 𝒱₂.A w₂.1)).val x + (0 : Omega01 X.j).val x) = ((Complex.I / 2) • (𝒱₁.A w₁.1 - 𝒱₂.A w₂.1)).val := funext fun _ => add_zero _
    rwa [e0] at e
  · have e : tanField Φ a u (fun x => Y x + F x) y = tanField Φ a u Y y + tanField Φ a u F y := map_add _ _ _
    rw [a4 y hy, e, b5 y hy, map_smul, Pi.smul_apply, sub_smul]
    abel

/-- `IsRelatedBy.change_shift` for some shift. -/
theorem IsRelated.change_shift (hO : HasStdCyls 𝓁 Z₀ a u) {w₁ : V₁ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {w₂ : V₂ × Dom (W.Γ → ℝ × ℝ) m (isMatched_mapBundle 𝒜 h) hℓ} {t : ℝ}
    (hr : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 w₁ w₂ t) (t' : ℝ) : IsRelated 𝒜 h D₀ D₁ hℓ m Z₀ 𝒱₁ 𝒱₂ 𝓁 w₁ w₂ t' := hr.imp fun _ h1 => h1.change_shift hO t'

end Map

/-! ## 4. Buildings whose trivial cylinders are orbit cylinders -/

section Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-- **The condition `HasStdCyls` for the building at the centre of a chart**, if its trivial cylinders are orbit cylinders. -/
theorem ChartData.hasStdCyls (X : ChartData δ) (hO : ∀ q p, X.B.IsCylPair q p → X.B.IsOrbitCyl p q) : HasStdCyls X.floorLev X.B.special X.B.a X.B.u := fun x hx => by
  have hx : X.B.IsTrivialCyl x := hx
  obtain ⟨-, z, hz, z', hz', -, hS, -⟩ := id hx
  have m1 : z ∈ connectedComponent x := (hS.symm.subset (Or.inl rfl)).2
  have m2 : z' ∈ connectedComponent x := (hS.symm.subset (Or.inr rfl)).2
  have c1 : connectedComponent x = connectedComponent z := connectedComponent_eq m1
  have c2 : connectedComponent x = connectedComponent z' := connectedComponent_eq m2
  have hp : X.B.IsCylPair z' z := ⟨hz', hz, c2 ▸ m1, (BuildingData.isTrivialCyl_congr c2).1 hx⟩
  exact ⟨z, z', c1 ▸ mem_connectedComponent, (mem_pts_iff X.hB).2 (Or.inl (Or.inl hz)), (mem_pts_iff X.hB).2 (Or.inl (Or.inr hz')), fun y hy hc => hS.subset ⟨hy, c1 ▸ hc⟩, (hO z' z hp).isStdCyl⟩

end Building

end SFT
